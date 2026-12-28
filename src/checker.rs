//! Name and type resolution for contract programs.
//!
//! `check` writes the type of every expression into the tree and rejects malformed
//! programs. Semantic questions such as refinement narrowing, coverage and
//! termination are left to the runtime and the verifier.

use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::model::{
    BinaryOp, Body, Category, ClauseKind, Domain, Expr, ExprKind, Failure, Function, KEYWORDS,
    Name, Pattern, PatternKind, Phase, Program, Quantifier, RecordDecl, RowResult, Span, SumDecl,
    Type, TypeDecl, UnaryOp, VariantDecl,
};
use crate::text;

/// Names in scope with their types. No name is in scope twice: a pattern or a binder that
/// would bind a visible name is refused.
type Env<'a> = Vec<(&'a str, Type)>;

/// Words that are no keywords and still name nothing a program declares or binds.
const RESERVED_NAMES: [&str; 3] = ["self", "result", "_"];
const BASE_TYPES: [&str; 4] = ["Int", "Bool", "List", "Multiset"];
/// The built-in functions, called like declared ones.
const BUILTINS: [&str; 5] = ["len", "ordered", "multiset", "min", "max"];
/// Every built-in name, which no function may take: the built-in functions and the binders.
const BUILTIN_NAMES: [&str; 7] = ["len", "ordered", "multiset", "min", "max", "all", "any"];

/// How many arguments a built-in function takes: `min` and `max` two integers, the others
/// one list.
fn builtin_arity(name: &str) -> usize {
    match name {
        "min" | "max" => 2,
        _ => 1,
    }
}

/// The nesting limit of the checker, counted in frames. Input that needs more is refused with
/// a resource limit instead of exhausting the native stack. The limit and the frame costs in
/// this module reproduce the depth limit of the first implementation, 5000 nested calls, so
/// the same inputs are refused and recorded behavior stays the same.
const FRAME_LIMIT: u32 = 5000;
/// Frames in use when the check of a declaration starts.
const DECLARATION_FRAMES: u32 = 8;
/// Frames in use when the check of a host argument starts.
const ARGUMENT_FRAMES: u32 = 7;
/// Frames in use when the walk over an expression for what it depends on starts.
const DEPENDENCY_FRAMES: u32 = 11;

fn fail(phase: Phase, category: Category, span: Span, message: impl Into<String>) -> Failure {
    Failure::fault(phase, category, span, message)
}

/// Types and constructors start uppercase, everything else lowercase.
fn reserve(name: &str, span: Span, upper: bool, extra: &[&str]) -> Result<(), Failure> {
    let is_upper = name.starts_with(|c: char| c.is_ascii_uppercase());
    let reserved = KEYWORDS.contains(&name) || RESERVED_NAMES.contains(&name);
    if reserved || extra.contains(&name) || is_upper != upper {
        return Err(fail(
            Phase::Resolve,
            Category::Name,
            span,
            format!("invalid or reserved name {name}"),
        ));
    }
    Ok(())
}

/// Everything reachable from `starts` along the edges of `graph`.
fn reach<'a>(
    starts: impl IntoIterator<Item = &'a str>,
    graph: &HashMap<&'a str, HashSet<&'a str>>,
) -> HashSet<&'a str> {
    let mut seen = HashSet::new();
    let mut stack: Vec<&str> = starts.into_iter().collect();
    while let Some(node) = stack.pop() {
        if seen.insert(node) {
            stack.extend(graph.get(node).into_iter().flatten());
        }
    }
    seen
}

/// A record copy binds weaker than every operator, so it must be parenthesized as an operand.
fn operand(e: &Expr) -> Result<(), Failure> {
    if matches!(e.kind, ExprKind::With { .. }) && !e.paren {
        return Err(fail(
            Phase::Check,
            Category::Syntax,
            e.span,
            "parenthesize a record copy used as an operand",
        ));
    }
    Ok(())
}

/// The fault for a pattern or a binder that would bind a name which is visible there.
fn already_bound(name: &str, span: Span) -> Failure {
    let message = format!("{name} is already bound");
    fail(Phase::Check, Category::Name, span, message)
}

/// The first name a pattern binds, with its place.
fn first_name(pattern: &Pattern) -> Option<(&Name, Span)> {
    match &pattern.kind {
        PatternKind::Wild => None,
        PatternKind::Bind(name) => Some((name, pattern.span)),
        PatternKind::Tag { subs, .. } => subs.iter().find_map(first_name),
    }
}

/// True when a pattern holds a `_` somewhere.
fn has_wildcard(pattern: &Pattern) -> bool {
    match &pattern.kind {
        PatternKind::Wild => true,
        PatternKind::Bind(_) => false,
        PatternKind::Tag { subs, .. } => subs.iter().any(has_wildcard),
    }
}

/// The declared type of a record field, or a fault located at `span`.
fn field<'p>(record: &'p RecordDecl, name: &str, span: Span) -> Result<&'p Type, Failure> {
    let field = record.fields.iter().find(|f| &*f.name == name);
    field.map(|f| &f.ty).ok_or_else(|| {
        fail(
            Phase::Check,
            Category::Type,
            span,
            format!("no field {name}"),
        )
    })
}

/// Resolves names and infers types for one program.
pub struct Checker<'p> {
    program: &'p Program,
    types: HashMap<&'p str, &'p TypeDecl>,
    funcs: HashMap<&'p str, &'p Function>,
    ctors: HashMap<&'p str, (&'p SumDecl, &'p VariantDecl)>,
    /// Frames in use, see `FRAME_LIMIT`.
    frames: Cell<u32>,
}

impl<'p> Checker<'p> {
    /// Collects the declared names. Rejects reserved, duplicate and ambiguous ones.
    fn new(program: &'p Program, frames: u32) -> Result<Checker<'p>, Failure> {
        let mut c = Checker {
            program,
            types: HashMap::new(),
            funcs: HashMap::new(),
            ctors: HashMap::new(),
            frames: Cell::new(frames),
        };
        for d in &program.types {
            let name = &**d.name();
            reserve(name, d.span(), true, &BASE_TYPES)?;
            if c.types.contains_key(name) || c.ctors.contains_key(name) {
                return Err(fail(
                    Phase::Resolve,
                    Category::Name,
                    d.span(),
                    format!("duplicate or ambiguous name {name}"),
                ));
            }
            c.types.insert(name, d);
            let TypeDecl::Sum(sum) = d else { continue };
            for v in &sum.variants {
                reserve(&v.name, v.span, true, &BASE_TYPES)?;
                if c.types.contains_key(&*v.name) || c.ctors.contains_key(&*v.name) {
                    let message = format!("duplicate or ambiguous constructor {}", v.name);
                    return Err(fail(Phase::Resolve, Category::Name, v.span, message));
                }
                c.ctors.insert(&v.name, (sum, v));
            }
        }
        for f in &program.functions {
            reserve(&f.name, f.span, false, &BUILTIN_NAMES)?;
            if c.funcs.insert(&f.name, f).is_some() {
                return Err(fail(
                    Phase::Resolve,
                    Category::Name,
                    f.span,
                    format!("duplicate function {}", f.name),
                ));
            }
        }
        Ok(c)
    }

    /// Runs a step that costs `frames` frames, refusing input that would exceed the limit.
    fn nested<T>(
        &self,
        frames: u32,
        step: impl FnOnce() -> Result<T, Failure>,
    ) -> Result<T, Failure> {
        let before = self.frames.get();
        if before + frames > FRAME_LIMIT {
            return Err(Failure::Resource);
        }
        self.frames.set(before + frames);
        let out = step()?;
        self.frames.set(before);
        Ok(out)
    }

    // ---- declarations ----

    fn resolve(&self, ty: &Type, span: Span) -> Result<(), Failure> {
        match ty {
            Type::Int | Type::Bool => Ok(()),
            Type::List(elem) => self.resolve(elem, span),
            Type::Named(name) if self.types.contains_key(&**name) => Ok(()),
            Type::Named(_) | Type::Multiset(_) | Type::Applied(..) => Err(fail(
                Phase::Resolve,
                Category::Name,
                span,
                format!("unknown type {ty}"),
            )),
        }
    }

    fn resolve_all(&self) -> Result<(), Failure> {
        for d in &self.program.types {
            match d {
                TypeDecl::Record(record) => {
                    let names: HashSet<&str> = record.fields.iter().map(|f| &*f.name).collect();
                    if names.len() != record.fields.len() {
                        let message = format!("duplicate field in {}", record.name);
                        return Err(fail(Phase::Resolve, Category::Name, record.span, message));
                    }
                    for f in &record.fields {
                        reserve(&f.name, f.span, false, &[])?;
                        self.resolve(&f.ty, f.span)?;
                    }
                }
                TypeDecl::Sum(sum) => {
                    for v in &sum.variants {
                        v.payload.iter().try_for_each(|t| self.resolve(t, v.span))?;
                    }
                }
                TypeDecl::Refine(refine) => self.resolve(&refine.base, refine.span)?,
            }
        }
        for f in &self.program.functions {
            f.params
                .iter()
                .try_for_each(|p| self.resolve(&p.ty, p.span))?;
            self.resolve(&f.ret, f.span)?;
        }
        Ok(())
    }

    // ---- dependency cycles ----

    /// The declared type names a type mentions.
    fn named(&self, ty: &Type, out: &mut HashSet<&'p str>) {
        match ty {
            Type::Int | Type::Bool => {}
            Type::List(inner) | Type::Multiset(inner) => self.named(inner, out),
            Type::Named(name) => out.extend(self.types.get_key_value(&**name).map(|(key, _)| *key)),
            Type::Applied(name, inner) => {
                out.extend(self.types.get_key_value(&**name).map(|(key, _)| *key));
                self.named(inner, out);
            }
        }
    }

    /// Functions called and types built by record or variant construction.
    /// Building a value checks its refinements, so construction is a dependency.
    fn deps<'e>(
        &self,
        exprs: impl IntoIterator<Item = &'e Expr>,
    ) -> Result<HashSet<&'p str>, Failure> {
        let mut out = HashSet::new();
        let mut pending: Vec<(&Expr, u32)> =
            exprs.into_iter().map(|e| (e, DEPENDENCY_FRAMES)).collect();
        while let Some((e, frames)) = pending.pop() {
            if frames > FRAME_LIMIT {
                return Err(Failure::Resource);
            }
            match &e.kind {
                ExprKind::Call { name, .. } => {
                    out.extend(self.funcs.get_key_value(&**name).map(|(key, _)| *key))
                }
                ExprKind::Record { name, .. } => {
                    out.extend(self.types.get_key_value(&**name).map(|(key, _)| *key))
                }
                ExprKind::Variant { name, .. } => {
                    out.extend(self.ctors.get(&**name).map(|(sum, _)| &*sum.name))
                }
                _ => {}
            }
            pending.extend(e.children().map(|kid| (kid, frames + 1)));
        }
        Ok(out)
    }

    /// Rejects recursive types, cycles through contract or refinement evaluation and mutual
    /// recursion. Direct recursion in a body is allowed.
    fn cycles(&self) -> Result<(), Failure> {
        let mut start: Vec<(&str, Span, HashSet<&str>)> = Vec::new();
        let mut full: HashMap<&str, HashSet<&str>> = HashMap::new();
        let mut bodies: HashMap<&str, HashSet<&str>> = HashMap::new();
        for d in &self.program.types {
            let mut deps = HashSet::new();
            match d {
                TypeDecl::Record(record) => record
                    .fields
                    .iter()
                    .for_each(|f| self.named(&f.ty, &mut deps)),
                TypeDecl::Sum(sum) => sum
                    .variants
                    .iter()
                    .flat_map(|v| &v.payload)
                    .for_each(|t| self.named(t, &mut deps)),
                TypeDecl::Refine(refine) => {
                    self.named(&refine.base, &mut deps);
                    deps.extend(self.deps([&refine.pred])?);
                }
            }
            full.insert(d.name(), deps.clone());
            start.push((d.name(), d.span(), deps));
        }
        for f in &self.program.functions {
            let body = f.body.exprs();
            let mut signature = HashSet::new();
            f.params
                .iter()
                .for_each(|p| self.named(&p.ty, &mut signature));
            self.named(&f.ret, &mut signature);
            signature.extend(self.deps(f.clauses.iter().map(|c| &c.expr))?);
            let called = self.deps(body)?;
            full.insert(&f.name, signature.union(&called).copied().collect());
            bodies.insert(&f.name, called);
            start.push((&f.name, f.span, signature));
        }
        for (name, span, deps) in &start {
            if reach(deps.iter().copied(), &full).contains(name) {
                let message = format!("{name} depends on itself through types or contracts");
                return Err(fail(Phase::Check, Category::Cycle, *span, message));
            }
        }
        for f in &self.program.functions {
            let name = &*f.name;
            let callees = bodies.get(name).into_iter().flatten();
            if callees
                .filter(|g| **g != name)
                .any(|g| reach([*g], &bodies).contains(name))
            {
                let message = format!("mutual recursion through {name} is not supported");
                return Err(fail(Phase::Check, Category::Cycle, f.span, message));
            }
        }
        Ok(())
    }

    // ---- types ----

    /// The base shape of a type with every refinement removed.
    fn strip(&self, ty: &Type) -> Result<Type, Failure> {
        // One frame per refinement and per element type, each with one more below it.
        self.nested(1, || {
            self.nested(1, || Ok(()))?;
            Ok(match ty {
                Type::List(elem) => Type::list_of(self.strip(elem)?),
                Type::Multiset(elem) => Type::Multiset(Rc::new(self.strip(elem)?)),
                Type::Named(name) => match self.types.get(&**name) {
                    Some(TypeDecl::Refine(refine)) => self.strip(&refine.base)?,
                    Some(TypeDecl::Record(_) | TypeDecl::Sum(_)) | None => ty.clone(),
                },
                Type::Int | Type::Bool | Type::Applied(..) => ty.clone(),
            })
        })
    }

    fn need(&self, actual: &Type, want: &Type, span: Span) -> Result<(), Failure> {
        if self.nested(1, || Ok(self.strip(actual)? != self.strip(want)?))? {
            return Err(fail(
                Phase::Check,
                Category::Type,
                span,
                format!("expected {want}, found {actual}"),
            ));
        }
        Ok(())
    }

    fn expect(&self, e: &Expr, env: &Env, want: &Type) -> Result<(), Failure> {
        self.nested(1, || {
            self.need(&self.infer(e, env, Some(want))?, want, e.span)
        })
    }

    /// The record declaration behind a type, refinements removed.
    fn record(&self, ty: &Type, span: Span) -> Result<&'p RecordDecl, Failure> {
        if let Type::Named(name) = self.nested(1, || self.strip(ty))?
            && let Some(TypeDecl::Record(record)) = self.types.get(&*name)
        {
            return Ok(record);
        }
        Err(fail(
            Phase::Check,
            Category::Type,
            span,
            format!("{ty} is not a record"),
        ))
    }

    // ---- program ----

    fn run(&self) -> Result<(), Failure> {
        self.resolve_all()?;
        if !self.funcs.contains_key("main") {
            return Err(fail(
                Phase::Resolve,
                Category::Name,
                Span::START,
                "program has no main function",
            ));
        }
        self.cycles()?;
        for d in &self.program.types {
            if let TypeDecl::Refine(refine) = d {
                self.expect(
                    &refine.pred,
                    &vec![("self", refine.base.clone())],
                    &Type::Bool,
                )?;
            }
        }
        self.program
            .functions
            .iter()
            .try_for_each(|f| self.nested(1, || self.function(f)))?;
        self.program
            .examples
            .iter()
            .try_for_each(|ex| self.expect(&ex.expr, &Env::new(), &Type::Bool))
    }

    fn function(&self, f: &'p Function) -> Result<(), Failure> {
        let mut env = Env::new();
        for p in &f.params {
            reserve(&p.name, p.span, false, &[])?;
            if env.iter().any(|(name, _)| *name == &*p.name) {
                return Err(fail(
                    Phase::Resolve,
                    Category::Name,
                    p.span,
                    format!("duplicate parameter {}", p.name),
                ));
            }
            env.push((&p.name, p.ty.clone()));
        }
        let mut post = env.clone();
        post.push(("result", f.ret.clone()));
        for c in &f.clauses {
            self.expect(
                &c.expr,
                if c.kind == ClauseKind::Requires {
                    &env
                } else {
                    &post
                },
                &Type::Bool,
            )?;
        }
        self.body(&f.body, &env, &f.ret)
    }

    /// Checks a body in the scope `env`: every guard is a Bool, every subject has a type and
    /// every row results in `ret`. A body under a row is checked in the scope of that row, so
    /// it sees the names the patterns of the row bind.
    fn body<'a>(&self, body: &'a Body, env: &Env<'a>, ret: &Type) -> Result<(), Failure> {
        let result = |result: &'a RowResult, scope: &Env<'a>| match result {
            RowResult::Expr(e) => self.expect(e, scope, ret),
            RowResult::Body { body, .. } => self.nested(1, || self.body(body, scope, ret)),
        };
        match body {
            Body::When(rows) => {
                for w in rows {
                    self.expect(&w.guard, env, &Type::Bool)?;
                    result(&w.result, env)?;
                }
            }
            Body::Match { subjects, rows } => {
                let subjects = subjects
                    .iter()
                    .map(|s| self.infer(s, env, None))
                    .collect::<Result<Vec<_>, _>>()?;
                for row in rows {
                    if row.patterns.len() != subjects.len() {
                        return Err(fail(
                            Phase::Check,
                            Category::Definition,
                            row.span,
                            "row needs one pattern per subject",
                        ));
                    }
                    let mut scope = env.clone();
                    let mut bound = HashSet::new();
                    for (pat, ty) in row.patterns.iter().zip(&subjects) {
                        self.pattern(pat, ty, env, &mut scope, &mut bound)?;
                    }
                    result(&row.result, &scope)?;
                }
            }
        }
        Ok(())
    }

    /// Checks a pattern against the type of what it matches and adds the names it binds to
    /// `scope`. A name may not equal one that is visible around the row, in `outer`, and not
    /// one the row already binds, in `bound`.
    fn pattern<'a>(
        &self,
        pat: &'a Pattern,
        ty: &Type,
        outer: &Env<'a>,
        scope: &mut Env<'a>,
        bound: &mut HashSet<&'a str>,
    ) -> Result<(), Failure> {
        let (name, subs) = match &pat.kind {
            PatternKind::Wild => return Ok(()),
            PatternKind::Bind(name) => {
                reserve(name, pat.span, false, &[])?;
                if outer.iter().any(|(visible, _)| *visible == &**name) {
                    return Err(already_bound(name, pat.span));
                }
                if !bound.insert(name) {
                    return Err(fail(
                        Phase::Check,
                        Category::Name,
                        pat.span,
                        format!("{name} is bound twice in one row"),
                    ));
                }
                scope.push((name, ty.clone()));
                return Ok(());
            }
            PatternKind::Tag { name, subs } => (name, subs),
        };
        let Some((sum, variant)) = self.ctors.get(&**name) else {
            return Err(fail(
                Phase::Resolve,
                Category::Name,
                pat.span,
                format!("unknown constructor {name}"),
            ));
        };
        if self.strip(ty)? != Type::Named(sum.name.clone()) {
            return Err(fail(
                Phase::Check,
                Category::Type,
                pat.span,
                format!("{name} does not match {ty}"),
            ));
        }
        if subs.len() != variant.payload.len() {
            let message = format!("{name} takes {} pattern(s)", variant.payload.len());
            return Err(fail(Phase::Check, Category::Type, pat.span, message));
        }
        for (sub, payload) in subs.iter().zip(&variant.payload) {
            self.nested(1, || self.pattern(sub, payload, outer, scope, bound))?;
        }
        Ok(())
    }

    /// Types `value is pattern`. The pattern tests a shape and binds nothing: it starts with a
    /// constructor and holds constructors and `_` only. It holds at least one `_`, since a
    /// pattern without one is a whole value, and that comparison is written with `==`.
    fn shape_test(
        &self,
        e: &Expr,
        value: &Expr,
        pattern: &Pattern,
        negated: bool,
        env: &Env,
    ) -> Result<Type, Failure> {
        let ty = self.infer(value, env, None)?;
        if let Some((name, span)) = first_name(pattern) {
            let message = format!("a pattern after 'is' binds no name, write _ in place of {name}");
            return Err(fail(Phase::Check, Category::Name, span, message));
        }
        // No name is left in the pattern, so nothing is added to a scope. The pattern is
        // checked against the type of the value before any advice names it as a value.
        self.pattern(
            pattern,
            &ty,
            &Env::new(),
            &mut Env::new(),
            &mut HashSet::new(),
        )?;
        if matches!(pattern.kind, PatternKind::Wild) {
            let message =
                "a pattern after 'is' starts with a constructor, _ alone fits every value";
            return Err(fail(Phase::Check, Category::Syntax, pattern.span, message));
        }
        if !has_wildcard(pattern) {
            let (word, sign) = if negated {
                ("is not", "!=")
            } else {
                ("is", "==")
            };
            // The source is quoted when the test stands in the program. A host argument is
            // parsed apart from it, and then the two words are named.
            let lines = text::split_lines(&self.program.source);
            let sides = [value.span, pattern.span].map(|span| text::excerpt(&lines, span));
            let advice = match &sides {
                [left, right] if !left.is_empty() && !right.is_empty() => {
                    format!("write {left} {sign} {right}")
                }
                _ => format!("write {sign} in place of {word}"),
            };
            let message = format!("a pattern without _ is a whole value, {advice}");
            return Err(fail(Phase::Check, Category::Syntax, e.span, message));
        }
        Ok(Type::Bool)
    }

    // ---- expressions ----

    /// True when the expression has no standalone type because of an empty list.
    fn blank(&self, e: &Expr) -> Result<bool, Failure> {
        let all_blank = |kids: &mut dyn Iterator<Item = &Expr>| -> Result<bool, Failure> {
            for kid in kids {
                if !self.nested(2, || self.blank(kid))? {
                    return Ok(false);
                }
            }
            Ok(true)
        };
        match &e.kind {
            ExprKind::List(items) => Ok(items.is_empty()),
            ExprKind::Binary {
                op: BinaryOp::Add, ..
            } => all_blank(&mut e.children()),
            ExprKind::Call { name, .. } if &**name == "multiset" => all_blank(&mut e.children()),
            _ => Ok(false),
        }
    }

    /// Type of `e`, with `want` as context for empty lists. Writes the type into the tree.
    fn infer(&self, e: &Expr, env: &Env, want: Option<&Type>) -> Result<Type, Failure> {
        let ty = self.nested(2, || self.infer_kind(e, env, want))?;
        e.set_ty(ty.clone());
        Ok(ty)
    }

    fn infer_kind(&self, e: &Expr, env: &Env, want: Option<&Type>) -> Result<Type, Failure> {
        match &e.kind {
            ExprKind::Int(_) => Ok(Type::Int),
            ExprKind::Bool(_) => Ok(Type::Bool),
            ExprKind::Name(name) => match env.iter().rev().find(|(bound, _)| *bound == &**name) {
                Some((_, ty)) => self.nested(1, || Ok(ty.clone())),
                None => Err(fail(
                    Phase::Resolve,
                    Category::Name,
                    e.span,
                    format!("unbound name {name}"),
                )),
            },
            ExprKind::List(items) => self.nested(1, || self.list(e, items, env, want)),
            ExprKind::Record { name, fields } => {
                let Some(TypeDecl::Record(decl)) = self.types.get(&**name) else {
                    return Err(fail(
                        Phase::Resolve,
                        Category::Name,
                        e.span,
                        format!("{name} is not a record type"),
                    ));
                };
                let given: HashSet<&str> = fields.iter().map(|(field, _)| &**field).collect();
                let complete = decl.fields.iter().all(|f| given.contains(&*f.name));
                if given.len() != fields.len() || given.len() != decl.fields.len() || !complete {
                    let message = format!("{name} needs each field exactly once");
                    return Err(fail(Phase::Check, Category::Type, e.span, message));
                }
                for (name, value) in fields {
                    self.expect(value, env, field(decl, name, e.span)?)?;
                }
                Ok(Type::Named(name.clone()))
            }
            ExprKind::Variant { name, args } => {
                let Some((sum, variant)) = self.ctors.get(&**name) else {
                    return Err(fail(
                        Phase::Resolve,
                        Category::Name,
                        e.span,
                        format!("unknown constructor {name}"),
                    ));
                };
                if args.len() != variant.payload.len() {
                    let message =
                        format!("{} takes {} value(s)", variant.name, variant.payload.len());
                    return Err(fail(Phase::Check, Category::Type, e.span, message));
                }
                for (arg, payload) in args.iter().zip(&variant.payload) {
                    self.expect(arg, env, payload)?;
                }
                Ok(Type::Named(sum.name.clone()))
            }
            ExprKind::With {
                base,
                field: name,
                value,
            } => {
                operand(base)?;
                let base_type = self.infer(base, env, None)?;
                let record = self.record(&base_type, base.span)?;
                self.expect(value, env, field(record, name, e.span)?)?;
                self.strip(&base_type)
            }
            ExprKind::Field { base, field: name } => {
                operand(base)?;
                let record = self.record(&self.infer(base, env, None)?, e.span)?;
                field(record, name, e.span).cloned()
            }
            ExprKind::Index { list, index } | ExprKind::Slice { list, start: index } => {
                operand(list)?;
                operand(index)?;
                let xs = self.strip(&self.infer(list, env, None)?)?;
                let Some(inner) = xs.elem().cloned() else {
                    let verb = if matches!(e.kind, ExprKind::Index { .. }) {
                        "index"
                    } else {
                        "slice"
                    };
                    return Err(fail(
                        Phase::Check,
                        Category::Type,
                        e.span,
                        format!("cannot {verb} {xs}"),
                    ));
                };
                self.expect(index, env, &Type::Int)?;
                Ok(if matches!(e.kind, ExprKind::Index { .. }) {
                    inner
                } else {
                    xs
                })
            }
            ExprKind::Segment { list, start, end } => {
                operand(list)?;
                let xs = self.strip(&self.infer(list, env, None)?)?;
                if xs.elem().is_none() {
                    let message = format!("cannot slice {xs}");
                    return Err(fail(Phase::Check, Category::Type, e.span, message));
                }
                for bound in start.iter().chain([end]) {
                    operand(bound)?;
                    self.expect(bound, env, &Type::Int)?;
                }
                Ok(xs)
            }
            ExprKind::InRange {
                item, low, high, ..
            } => {
                for part in [item, low, high] {
                    operand(part)?;
                    self.expect(part, env, &Type::Int)?;
                }
                Ok(Type::Bool)
            }
            ExprKind::Quantified {
                quantifier,
                name,
                name_span,
                domain,
                test,
            } => self.nested(1, || {
                self.quantified(*quantifier, name, *name_span, domain, test, env)
            }),
            ExprKind::Is {
                value,
                pattern,
                negated,
            } => self.nested(1, || self.shape_test(e, value, pattern, *negated, env)),
            ExprKind::Call { name, args } => self.nested(1, || self.call(e, name, args, env, want)),
            ExprKind::Unary { op, operand: kid } => {
                operand(kid)?;
                let ty = match op {
                    UnaryOp::Neg => Type::Int,
                    UnaryOp::Not => Type::Bool,
                };
                self.expect(kid, env, &ty)?;
                Ok(ty)
            }
            ExprKind::Binary { op, left, right } => {
                self.nested(1, || self.binary(e, *op, left, right, env, want))
            }
        }
    }

    fn list(
        &self,
        e: &Expr,
        items: &[Expr],
        env: &Env,
        want: Option<&Type>,
    ) -> Result<Type, Failure> {
        let hint = match want {
            Some(want) => self.strip(want)?.elem().cloned(),
            None => None,
        };
        let mut known = None;
        for (i, item) in items.iter().enumerate() {
            if !self.blank(item)? {
                known = Some(i);
                break;
            }
        }
        let elem = match known {
            Some(i) => Some(self.infer(&items[i], env, hint.as_ref())?),
            None => hint,
        };
        let Some(elem) = elem else {
            let message = "cannot infer the element type of an empty list";
            return Err(fail(Phase::Check, Category::Type, e.span, message));
        };
        for (i, item) in items.iter().enumerate() {
            if Some(i) != known {
                self.expect(item, env, &elem)?;
            }
        }
        let ty = Type::list_of(self.strip(&elem)?);
        Ok(match want {
            Some(want) if self.strip(want)? == ty => want.clone(),
            _ => ty,
        })
    }

    /// Types a binder: the domain in the scope around it, the test with the bound name added.
    /// The name has the element type with its refinement, and must not equal a name that is
    /// visible where the binder stands.
    fn quantified(
        &self,
        quantifier: Quantifier,
        name: &Name,
        name_span: Span,
        domain: &Domain,
        test: &Expr,
        env: &Env,
    ) -> Result<Type, Failure> {
        if env.iter().any(|(visible, _)| *visible == &**name) {
            return Err(already_bound(name, name_span));
        }
        reserve(name, name_span, false, &[])?;
        let bound = match domain {
            Domain::List(list) => {
                operand(list)?;
                let ty = self.infer(list, env, None)?;
                let elem = ty.declared_elem(&self.types).cloned();
                elem.ok_or_else(|| {
                    let message = format!("{quantifier} needs a list or a range, found {ty}");
                    fail(Phase::Check, Category::Type, list.span, message)
                })?
            }
            Domain::Range { low, high } => {
                for end in [low, high] {
                    operand(end)?;
                    self.expect(end, env, &Type::Int)?;
                }
                Type::Int
            }
        };
        let mut scope = env.clone();
        scope.push((name, bound));
        self.expect(test, &scope, &Type::Bool)?;
        Ok(Type::Bool)
    }

    fn call(
        &self,
        e: &Expr,
        name: &str,
        args: &[Expr],
        env: &Env,
        want: Option<&Type>,
    ) -> Result<Type, Failure> {
        let f = self.funcs.get(name);
        if f.is_none() && !BUILTINS.contains(&name) {
            return Err(fail(
                Phase::Resolve,
                Category::Name,
                e.span,
                format!("unknown function {name}"),
            ));
        }
        let wrong_count = || {
            fail(
                Phase::Check,
                Category::Type,
                e.span,
                format!("wrong number of arguments to {name}"),
            )
        };
        if args.len() != f.map_or(builtin_arity(name), |f| f.params.len()) {
            return Err(wrong_count());
        }
        if let Some(f) = f {
            for (arg, p) in args.iter().zip(&f.params) {
                self.expect(arg, env, &p.ty)?;
            }
            return Ok(f.ret.clone());
        }
        if matches!(name, "min" | "max") {
            for arg in args {
                self.expect(arg, env, &Type::Int)?;
            }
            return Ok(Type::Int);
        }
        let [first] = args else {
            return Err(wrong_count());
        };
        if name == "ordered" {
            self.expect(first, env, &Type::list_of(Type::Int))?;
            return Ok(Type::Bool);
        }
        let hint = match want {
            Some(Type::Multiset(inner)) if name == "multiset" => Some(Type::List(inner.clone())),
            _ => None,
        };
        let Some(inner) = self
            .strip(&self.infer(first, env, hint.as_ref())?)?
            .elem()
            .cloned()
        else {
            return Err(fail(
                Phase::Check,
                Category::Type,
                e.span,
                format!("{name} expects a list"),
            ));
        };
        Ok(if name == "len" {
            Type::Int
        } else {
            Type::Multiset(Rc::new(inner))
        })
    }

    /// Infers both operands, letting the typed side give context to an empty list.
    fn pair(
        &self,
        left: &Expr,
        right: &Expr,
        env: &Env,
        want: Option<&Type>,
    ) -> Result<(Type, Type), Failure> {
        if self.blank(left)? && !self.blank(right)? {
            let rt = self.infer(right, env, want)?;
            return Ok((self.infer(left, env, Some(&rt))?, rt));
        }
        let lt = self.infer(left, env, want)?;
        let rt = self.infer(right, env, Some(&lt))?;
        Ok((lt, rt))
    }

    fn binary(
        &self,
        e: &Expr,
        op: BinaryOp,
        left: &Expr,
        right: &Expr,
        env: &Env,
        want: Option<&Type>,
    ) -> Result<Type, Failure> {
        operand(left)?;
        operand(right)?;
        let chained = |kid: &Expr| {
            matches!(kid.kind, ExprKind::Binary { op, .. } if op.is_comparison()) && !kid.paren
        };
        if op.is_comparison() && (chained(left) || chained(right)) {
            let message = "comparisons do not chain, parenthesize or use and";
            return Err(fail(Phase::Check, Category::Syntax, e.span, message));
        }
        match op {
            BinaryOp::And | BinaryOp::Or | BinaryOp::Implies => {
                self.expect(left, env, &Type::Bool)?;
                self.expect(right, env, &Type::Bool)?;
                Ok(Type::Bool)
            }
            BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Mod => {
                self.expect(left, env, &Type::Int)?;
                self.expect(right, env, &Type::Int)?;
                Ok(Type::Int)
            }
            BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                self.expect(left, env, &Type::Int)?;
                self.expect(right, env, &Type::Int)?;
                Ok(Type::Bool)
            }
            BinaryOp::Eq | BinaryOp::Ne => {
                let (lt, rt) = self.nested(1, || self.pair(left, right, env, None))?;
                self.need(&rt, &lt, right.span)?;
                Ok(Type::Bool)
            }
            BinaryOp::In | BinaryOp::NotIn => {
                let (lt, rt) = if self.blank(left)? {
                    let rt = self.infer(right, env, None)?;
                    (self.infer(left, env, self.strip(&rt)?.elem())?, rt)
                } else {
                    let lt = self.infer(left, env, None)?;
                    let rt = self.infer(right, env, Some(&Type::list_of(lt.clone())))?;
                    (lt, rt)
                };
                let Some(inner) = self.strip(&rt)?.elem().cloned() else {
                    let message = format!("membership needs a list, found {rt}");
                    return Err(fail(Phase::Check, Category::Type, right.span, message));
                };
                self.need(&lt, &inner, left.span)?;
                Ok(Type::Bool)
            }
            BinaryOp::Add => {
                let hint = match want {
                    Some(want) if self.strip(want)?.elem().is_some() => Some(want),
                    _ => None,
                };
                let (lt, rt) = self.nested(1, || self.pair(left, right, env, hint))?;
                if self.strip(&lt)? == Type::Int && self.strip(&rt)? == Type::Int {
                    return Ok(Type::Int);
                }
                if self.strip(&lt)?.elem().is_none() {
                    return Err(fail(
                        Phase::Check,
                        Category::Type,
                        e.span,
                        format!("cannot add {lt} and {rt}"),
                    ));
                }
                self.need(&rt, &lt, right.span)?;
                self.strip(&lt)
            }
        }
    }
}

/// Resolves and type checks the program, writing the type of every expression.
pub fn check(program: &Program) -> Result<(), Failure> {
    Checker::new(program, DECLARATION_FRAMES)?.run()
}

/// Type checks closed argument expressions against the parameters of main.
pub fn check_args(program: &Program, args: &[Expr]) -> Result<(), Failure> {
    let checker = Checker::new(program, ARGUMENT_FRAMES)?;
    let Some(main) = checker.funcs.get("main") else {
        return Err(fail(
            Phase::Resolve,
            Category::Name,
            Span::START,
            "program has no main function",
        ));
    };
    if args.len() != main.params.len() {
        let message = format!("main takes {} argument(s)", main.params.len());
        return Err(fail(Phase::Check, Category::Type, main.span, message));
    }
    args.iter()
        .zip(&main.params)
        .try_for_each(|(arg, param)| checker.expect(arg, &Env::new(), &param.ty))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser;

    fn checked(source: &str) -> Program {
        let program = parser::parse(source).expect("the source parses");
        check(&program).expect("the source checks");
        program
    }

    fn shown(ty: Option<&Type>) -> String {
        ty.map(Type::to_string).unwrap_or_default()
    }

    #[test]
    fn builtins_and_examples_get_their_types() {
        let program = checked(
            "fn main(xs: List<Int>) -> Bool\n  when true => multiset(xs) == multiset(xs + [])\n\
             example ordered([1, 2, 2]) and not ordered([2, 1])\nexample multiset([1, 2]) == multiset([2, 1])\n",
        );
        let Body::When(rows) = &program.functions[0].body else {
            panic!("main has when rows")
        };
        let RowResult::Expr(comparison) = &rows[0].result else {
            panic!("the row results in an expression")
        };
        assert_eq!(
            shown(comparison.child(0).and_then(Expr::ty)),
            "Multiset<Int>"
        );
        assert_eq!(
            shown(comparison.child(1).and_then(Expr::ty)),
            "Multiset<Int>"
        );
        assert_eq!(
            shown(
                comparison
                    .child(1)
                    .and_then(|call| call.child(0))
                    .and_then(Expr::ty)
            ),
            "List<Int>"
        );
        assert_eq!(shown(program.examples[0].expr.ty()), "Bool");
    }
}
