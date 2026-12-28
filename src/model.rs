//! Common model for the contract language: source spans, diagnostics, types, runtime values
//! and the syntax tree. Pure data, no parser or runtime logic.
//!
//! The parser builds the tree, the checker writes the type of every expression into it once,
//! and the runtime, the search and the verifier only read it.

use std::cell::OnceCell;
use std::collections::HashMap;
use std::fmt;
use std::rc::Rc;

pub use crate::int::Int;

/// An identifier or type name. Shared, so trees and values copy names cheaply.
pub type Name = Rc<str>;

// ---- Source locations and errors ----

/// The reserved words. The tokenizer reads none of them as a name, and the checker refuses
/// them as names. The last four have no use yet. They are kept free for later forms, since a
/// word cannot be reserved once programs may use it as a name.
pub const KEYWORDS: [&str; 21] = [
    "fn",
    "type",
    "example",
    "requires",
    "ensures",
    "when",
    "match",
    "where",
    "with",
    "and",
    "or",
    "not",
    "implies",
    "in",
    "is",
    "true",
    "false",
    "use",
    "let",
    "otherwise",
    "import",
];

/// 1-based line and column, counted in characters. The end position is exclusive.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Span {
    pub line: u32,
    pub col: u32,
    pub end_line: u32,
    pub end_col: u32,
}

impl Span {
    /// The start of the source, used when a problem has no better location.
    pub const START: Span = Span {
        line: 1,
        col: 1,
        end_line: 1,
        end_col: 1,
    };

    /// The span from the start of `self` to the end of `end`.
    pub fn to(self, end: Span) -> Span {
        Span {
            line: self.line,
            col: self.col,
            end_line: end.end_line,
            end_col: end.end_col,
        }
    }
}

/// The stage of processing that found a problem.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    Parse,
    Resolve,
    Check,
    Run,
}

/// What kind of rule a diagnostic is about. `Definition` means a gap, an overlap or an
/// undefined guard. `Requires` is a caller fault, `Post` a function fault. `Bounds` covers
/// index and slice reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Category {
    Syntax,
    Name,
    Type,
    Requires,
    Post,
    Definition,
    Bounds,
    Cycle,
    Refinement,
    Example,
}

/// A definite problem located in the source, from any phase.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub phase: Phase,
    pub category: Category,
    pub span: Span,
    pub message: String,
}

/// Which kind of work ran out of budget.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage {
    Translation,
    Proof,
    Execution,
}

/// An inconclusive result. No semantic answer exists, which is not a diagnostic.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Limit {
    pub stage: Stage,
    pub span: Span,
    pub message: String,
}

/// Every way work on a program can end without a result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Failure {
    /// A definite failure in any phase, with its located diagnostic.
    Fault(Diagnostic),
    /// A resource budget ended work early.
    Limit(Limit),
    /// Input nested too deeply to process. Reported as "resource limit reached".
    Resource,
}

impl Failure {
    pub fn fault(
        phase: Phase,
        category: Category,
        span: Span,
        message: impl Into<String>,
    ) -> Failure {
        Failure::Fault(Diagnostic {
            phase,
            category,
            span,
            message: message.into(),
        })
    }
}

impl fmt::Display for Phase {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Phase::Parse => "parse",
            Phase::Resolve => "resolve",
            Phase::Check => "check",
            Phase::Run => "run",
        })
    }
}

impl fmt::Display for Category {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Category::Syntax => "syntax",
            Category::Name => "name",
            Category::Type => "type",
            Category::Requires => "requires",
            Category::Post => "post",
            Category::Definition => "definition",
            Category::Bounds => "bounds",
            Category::Cycle => "cycle",
            Category::Refinement => "refinement",
            Category::Example => "example",
        })
    }
}

impl fmt::Display for Stage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Stage::Translation => "translation",
            Stage::Proof => "proof",
            Stage::Execution => "execution",
        })
    }
}

// ---- Types ----

/// A type as written in a signature or assigned by the checker. Shown in source notation.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Type {
    Int,
    Bool,
    List(Rc<Type>),
    /// The type of `multiset(xs)`. It cannot be written in source.
    Multiset(Rc<Type>),
    /// A declared record, sum or refinement, or a name still to be resolved.
    Named(Name),
    /// A written `Name<T>` whose head is not `List`. No declaration can make it valid, so
    /// the checker rejects it. It is kept as written for that diagnostic.
    Applied(Name, Rc<Type>),
}

impl Type {
    pub fn list_of(elem: Type) -> Type {
        Type::List(Rc::new(elem))
    }

    /// The element type of a list type.
    pub fn elem(&self) -> Option<&Type> {
        match self {
            Type::List(elem) => Some(elem),
            Type::Int | Type::Bool | Type::Multiset(_) | Type::Named(_) | Type::Applied(..) => None,
        }
    }

    /// The element type of a list type as declared. Refinements of the list are looked through
    /// and the refinement of the element is kept. `decls` holds the declared types by name.
    /// Nothing when the type is no list.
    pub fn declared_elem<'t>(&'t self, decls: &HashMap<&str, &'t TypeDecl>) -> Option<&'t Type> {
        let mut ty = self;
        loop {
            match ty {
                Type::List(elem) => return Some(elem),
                Type::Named(name) => match decls.get(&**name) {
                    Some(TypeDecl::Refine(refine)) => ty = &refine.base,
                    Some(TypeDecl::Record(_) | TypeDecl::Sum(_)) | None => return None,
                },
                Type::Int | Type::Bool | Type::Multiset(_) | Type::Applied(..) => return None,
            }
        }
    }
}

impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Type::Int => f.write_str("Int"),
            Type::Bool => f.write_str("Bool"),
            Type::List(elem) => write!(f, "List<{elem}>"),
            Type::Multiset(elem) => write!(f, "Multiset<{elem}>"),
            Type::Named(name) => f.write_str(name),
            Type::Applied(name, inner) => write!(f, "{name}<{inner}>"),
        }
    }
}

// ---- Runtime values ----

/// An immutable runtime value. Copies share structure. Equality is structural, and the
/// order exists only to give multisets one canonical form.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Value {
    Int(Int),
    Bool(bool),
    List(Rc<[Value]>),
    Record(Rc<Record>),
    Variant(Rc<Variant>),
    Multiset(Rc<Multiset>),
}

/// A record value. `fields` are (name, value) pairs in declaration order.
#[derive(Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Record {
    pub type_name: Name,
    pub fields: Vec<(Name, Value)>,
}

/// One alternative of a sum type with its payload.
#[derive(Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Variant {
    pub type_name: Name,
    pub tag: Name,
    pub payload: Vec<Value>,
}

/// Element counts of a list. Two multisets are equal when every element has the same count.
#[derive(Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Multiset {
    /// (element, count) pairs with count > 0, sorted by element so equal multisets are identical.
    counts: Vec<(Value, usize)>,
}

impl Multiset {
    /// Counts the elements of a list.
    pub fn of(elements: &[Value]) -> Multiset {
        let mut sorted: Vec<&Value> = elements.iter().collect();
        sorted.sort();
        Multiset::from_counts(
            sorted
                .chunk_by(|a, b| a == b)
                .map(|run| (run[0].clone(), run.len())),
        )
    }

    /// Builds a multiset from (element, count) pairs with distinct elements.
    pub fn from_counts(counts: impl IntoIterator<Item = (Value, usize)>) -> Multiset {
        let mut counts: Vec<_> = counts.into_iter().filter(|(_, count)| *count > 0).collect();
        counts.sort();
        Multiset { counts }
    }

    /// The (element, count) pairs in canonical order.
    pub fn counts(&self) -> &[(Value, usize)] {
        &self.counts
    }

    /// How often `element` occurs.
    pub fn count(&self, element: &Value) -> usize {
        self.counts
            .binary_search_by(|(v, _)| v.cmp(element))
            .map_or(0, |i| self.counts[i].1)
    }
}

impl Value {
    pub fn list(elements: impl IntoIterator<Item = Value>) -> Value {
        Value::List(elements.into_iter().collect())
    }

    pub fn record(type_name: Name, fields: Vec<(Name, Value)>) -> Value {
        Value::Record(Rc::new(Record { type_name, fields }))
    }

    pub fn variant(type_name: Name, tag: Name, payload: Vec<Value>) -> Value {
        Value::Variant(Rc::new(Variant {
            type_name,
            tag,
            payload,
        }))
    }

    /// The whole value in source-like notation, or nothing when it takes more than `limit`
    /// bytes.
    pub fn text_within(&self, limit: usize) -> Option<String> {
        let mut text = Text::new(limit);
        text.value(self).is_ok().then_some(text.out)
    }

    /// Whether a condition holding this value counts as true. Checked programs only ask
    /// this of Booleans. Of the other values, zero and the empty list count as false.
    pub fn truthy(&self) -> bool {
        match self {
            Value::Bool(flag) => *flag,
            Value::Int(n) => !n.is_zero(),
            Value::List(elements) => !elements.is_empty(),
            Value::Record(_) | Value::Variant(_) | Value::Multiset(_) => true,
        }
    }
}

/// The bytes a value may take inside a message. Parts of a value can be shared, so a value
/// built in a few steps can have a text far larger than itself. A longer one ends in `...`.
/// The answer of `run` has a limit of its own, see `runtime::display`.
pub const SHOWN_LIMIT: usize = 65_536;

/// Renders a value in source-like notation, cut off after `SHOWN_LIMIT` bytes.
impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut text = Text::new(SHOWN_LIMIT);
        // A cut text is shown as far as it goes.
        let _ = text.value(self);
        f.write_str(&text.out)
    }
}

impl fmt::Display for Multiset {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut text = Text::new(SHOWN_LIMIT);
        let _ = text.multiset(self);
        f.write_str(&text.out)
    }
}

/// The text ran out of room and ends in `...`. Nothing is written after it.
struct Cut;

/// The text of a value while it is written.
struct Text {
    out: String,
    /// The bytes that may still be written.
    left: usize,
}

impl Text {
    fn new(limit: usize) -> Text {
        Text {
            out: String::new(),
            left: limit,
        }
    }

    fn put(&mut self, part: &str) -> Result<(), Cut> {
        let Some(left) = self.left.checked_sub(part.len()) else {
            self.out.push_str("...");
            return Err(Cut);
        };
        self.left = left;
        self.out.push_str(part);
        Ok(())
    }

    fn value(&mut self, value: &Value) -> Result<(), Cut> {
        match value {
            Value::Bool(flag) => self.put(if *flag { "true" } else { "false" }),
            Value::Int(n) => self.put(&n.to_string()),
            Value::List(elements) => {
                self.put("[")?;
                self.separated(elements)?;
                self.put("]")
            }
            Value::Record(record) => {
                self.put(&record.type_name)?;
                self.put(" { ")?;
                for (i, (name, value)) in record.fields.iter().enumerate() {
                    self.put(if i > 0 { ", " } else { "" })?;
                    self.put(name)?;
                    self.put(" = ")?;
                    self.value(value)?;
                }
                self.put(" }")
            }
            Value::Variant(variant) => {
                self.put(&variant.tag)?;
                if variant.payload.is_empty() {
                    return Ok(());
                }
                self.put("(")?;
                self.separated(&variant.payload)?;
                self.put(")")
            }
            Value::Multiset(multiset) => self.multiset(multiset),
        }
    }

    /// Entries are shown in the order of their text, and one that was cut off comes last.
    fn multiset(&mut self, multiset: &Multiset) -> Result<(), Cut> {
        self.put("{")?;
        let mut entries = Vec::new();
        for (value, count) in &multiset.counts {
            let mut entry = Text::new(self.left);
            let written = entry
                .value(value)
                .and_then(|()| entry.put(&format!(": {count}")));
            self.left = entry.left;
            if written.is_err() {
                entries.sort();
                entries.push(entry.out);
                self.out.push_str(&entries.join(", "));
                return Err(Cut);
            }
            entries.push(entry.out);
        }
        entries.sort();
        self.out.push_str(&entries.join(", "));
        self.put("}")
    }

    fn separated(&mut self, values: &[Value]) -> Result<(), Cut> {
        for (i, value) in values.iter().enumerate() {
            self.put(if i > 0 { ", " } else { "" })?;
            self.value(value)?;
        }
        Ok(())
    }
}

// ---- Syntax tree ----

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    Neg,
    Not,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    /// Division that rounds down. The divisor must be positive.
    Div,
    /// The remainder of that division, never negative. The divisor must be positive.
    Mod,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    In,
    NotIn,
    And,
    Or,
    Implies,
}

impl BinaryOp {
    /// `and`, `or` and `implies` evaluate their right side only when the left side leaves the
    /// answer open.
    pub fn is_lazy(self) -> bool {
        matches!(self, BinaryOp::And | BinaryOp::Or | BinaryOp::Implies)
    }

    /// The one-per-expression comparison operators. Two of them do not chain without parentheses.
    pub fn is_comparison(self) -> bool {
        match self {
            BinaryOp::Eq
            | BinaryOp::Ne
            | BinaryOp::Lt
            | BinaryOp::Le
            | BinaryOp::Gt
            | BinaryOp::Ge => true,
            BinaryOp::In | BinaryOp::NotIn => true,
            BinaryOp::Add
            | BinaryOp::Sub
            | BinaryOp::Mul
            | BinaryOp::Div
            | BinaryOp::Mod
            | BinaryOp::And
            | BinaryOp::Or
            | BinaryOp::Implies => false,
        }
    }
}

impl fmt::Display for BinaryOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            BinaryOp::Add => "+",
            BinaryOp::Sub => "-",
            BinaryOp::Mul => "*",
            BinaryOp::Div => "/",
            BinaryOp::Mod => "%",
            BinaryOp::Eq => "==",
            BinaryOp::Ne => "!=",
            BinaryOp::Lt => "<",
            BinaryOp::Le => "<=",
            BinaryOp::Gt => ">",
            BinaryOp::Ge => ">=",
            BinaryOp::In => "in",
            BinaryOp::NotIn => "not in",
            BinaryOp::And => "and",
            BinaryOp::Or => "or",
            BinaryOp::Implies => "implies",
        })
    }
}

/// Which of the two binder forms a test stands under.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Quantifier {
    /// True when the test holds for every element.
    All,
    /// True when the test holds for at least one element.
    Any,
}

impl Quantifier {
    /// The binder a built-in name starts, if it is one.
    pub fn named(name: &str) -> Option<Quantifier> {
        match name {
            "all" => Some(Quantifier::All),
            "any" => Some(Quantifier::Any),
            _ => None,
        }
    }
}

impl fmt::Display for Quantifier {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Quantifier::All => "all",
            Quantifier::Any => "any",
        })
    }
}

/// What the name of a binder runs over.
#[derive(Debug)]
pub enum Domain {
    /// The elements of a list, in order.
    List(Box<Expr>),
    /// `low..high`, the integers from `low` up to but not including `high`.
    Range { low: Box<Expr>, high: Box<Expr> },
}

impl Domain {
    /// The `i`-th expression of the domain in evaluation order.
    pub fn part(&self, i: usize) -> Option<&Expr> {
        match (self, i) {
            (Domain::List(list), 0) => Some(list),
            (Domain::Range { low, .. }, 0) => Some(low),
            (Domain::Range { high, .. }, 1) => Some(high),
            (Domain::List(_) | Domain::Range { .. }, _) => None,
        }
    }

    /// How many expressions the domain holds.
    pub fn parts(&self) -> usize {
        match self {
            Domain::List(_) => 1,
            Domain::Range { .. } => 2,
        }
    }
}

/// An expression with its source span.
#[derive(Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
    /// True when the source wrapped the node in parentheses, which lets the checker tell a
    /// group from a comparison chain and from a bare `with`.
    pub paren: bool,
    ty: OnceCell<Type>,
}

/// The forms of an expression. `self` and `result` are ordinary names.
#[derive(Debug)]
pub enum ExprKind {
    Int(Int),
    Bool(bool),
    Name(Name),
    /// An empty literal gets its type from context.
    List(Vec<Expr>),
    /// `Name { field = value, ... }` with the fields in source order.
    Record {
        name: Name,
        fields: Vec<(Name, Expr)>,
    },
    /// `Name` or `Name(payload, ...)`.
    Variant {
        name: Name,
        args: Vec<Expr>,
    },
    /// `base with field = value`.
    With {
        base: Box<Expr>,
        field: Name,
        value: Box<Expr>,
    },
    Field {
        base: Box<Expr>,
        field: Name,
    },
    Index {
        list: Box<Expr>,
        index: Box<Expr>,
    },
    /// `list[start:]`, the suffix from `start`.
    Slice {
        list: Box<Expr>,
        start: Box<Expr>,
    },
    /// `list[start:end]` or `list[:end]`, the elements from `start` up to but not including
    /// `end`. A missing start is 0.
    Segment {
        list: Box<Expr>,
        start: Option<Box<Expr>>,
        end: Box<Expr>,
    },
    /// `item in low..high`, or `item not in low..high` when `negated`. It says
    /// `low <= item and item < high`, so `high` is skipped when the first part is false.
    InRange {
        item: Box<Expr>,
        low: Box<Expr>,
        high: Box<Expr>,
        negated: bool,
    },
    /// `all(name in domain, test)` or `any(name in domain, test)`. The name is visible only in
    /// the test, which is evaluated for every element of the domain.
    Quantified {
        quantifier: Quantifier,
        name: Name,
        name_span: Span,
        domain: Domain,
        test: Box<Expr>,
    },
    /// `value is Pattern`, or `value is not Pattern` when `negated`: whether the value has the
    /// shape of the pattern. The checker allows constructors and `_` in it only, so nothing
    /// is bound.
    Is {
        value: Box<Expr>,
        pattern: Pattern,
        negated: bool,
    },
    Call {
        name: Name,
        args: Vec<Expr>,
    },
    Unary {
        op: UnaryOp,
        operand: Box<Expr>,
    },
    Binary {
        op: BinaryOp,
        left: Box<Expr>,
        right: Box<Expr>,
    },
}

impl Expr {
    pub fn new(kind: ExprKind, span: Span) -> Expr {
        Expr {
            kind,
            span,
            paren: false,
            ty: OnceCell::new(),
        }
    }

    /// The type the checker assigned, absent before checking.
    pub fn ty(&self) -> Option<&Type> {
        self.ty.get()
    }

    /// Records the checked type. The first assignment stays.
    pub fn set_ty(&self, ty: Type) {
        // A second check of the same tree finds the same type, so a filled cell is left alone.
        drop(self.ty.set(ty));
    }

    /// The `i`-th operand in evaluation order. The test of a binder comes after its domain.
    pub fn child(&self, i: usize) -> Option<&Expr> {
        fn pair<'a>(first: &'a Expr, second: &'a Expr, i: usize) -> Option<&'a Expr> {
            [first, second].get(i).copied()
        }
        match &self.kind {
            ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Name(_) => None,
            ExprKind::List(items) => items.get(i),
            ExprKind::Variant { args, .. } | ExprKind::Call { args, .. } => args.get(i),
            ExprKind::Record { fields, .. } => fields.get(i).map(|(_, value)| value),
            ExprKind::Field { base, .. } => (i == 0).then_some(&**base),
            ExprKind::Unary { operand, .. } => (i == 0).then_some(&**operand),
            ExprKind::Is { value, .. } => (i == 0).then_some(&**value),
            ExprKind::With { base, value, .. } => pair(base, value, i),
            ExprKind::Index { list, index } => pair(list, index, i),
            ExprKind::Slice { list, start } => pair(list, start, i),
            ExprKind::Segment { list, start, end } => [Some(&**list), start.as_deref(), Some(end)]
                .into_iter()
                .flatten()
                .nth(i),
            ExprKind::InRange {
                item, low, high, ..
            } => [&**item, low, high].get(i).copied(),
            ExprKind::Quantified { domain, test, .. } => domain
                .part(i)
                .or_else(|| (i == domain.parts()).then_some(&**test)),
            ExprKind::Binary { left, right, .. } => pair(left, right, i),
        }
    }

    /// The operands in evaluation order.
    pub fn children(&self) -> impl Iterator<Item = &Expr> {
        (0..).map_while(|i| self.child(i))
    }

    /// The node and everything under it, parents before children, left to right.
    pub fn walk(&self) -> Vec<&Expr> {
        let mut out = Vec::new();
        let mut pending = vec![self];
        while let Some(e) = pending.pop() {
            out.push(e);
            let first = pending.len();
            pending.extend(e.children());
            pending[first..].reverse();
        }
        out
    }
}

impl ExprKind {
    /// Moves the operands out, leaving a childless node behind.
    fn take_children(&mut self) -> Vec<Expr> {
        if matches!(
            self,
            ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Name(_)
        ) {
            return Vec::new();
        }
        match std::mem::replace(self, ExprKind::Bool(false)) {
            ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Name(_) => Vec::new(),
            ExprKind::List(items) => items,
            ExprKind::Variant { args, .. } | ExprKind::Call { args, .. } => args,
            ExprKind::Record { fields, .. } => fields.into_iter().map(|(_, value)| value).collect(),
            ExprKind::Field { base, .. } => vec![*base],
            ExprKind::Unary { operand, .. } => vec![*operand],
            ExprKind::Is { value, .. } => vec![*value],
            ExprKind::With { base, value, .. } => vec![*base, *value],
            ExprKind::Index { list, index } => vec![*list, *index],
            ExprKind::Slice { list, start } => vec![*list, *start],
            ExprKind::Segment { list, start, end } => [Some(list), start, Some(end)]
                .into_iter()
                .flatten()
                .map(|e| *e)
                .collect(),
            ExprKind::InRange {
                item, low, high, ..
            } => vec![*item, *low, *high],
            ExprKind::Quantified { domain, test, .. } => match domain {
                Domain::List(list) => vec![*list, *test],
                Domain::Range { low, high } => vec![*low, *high, *test],
            },
            ExprKind::Binary { left, right, .. } => vec![*left, *right],
        }
    }
}

/// Frees a tree without recursion. A long operator chain nests as deep as it is long, and
/// the default recursive drop would exhaust the native stack on it.
impl Drop for Expr {
    fn drop(&mut self) {
        let mut pending = self.kind.take_children();
        while let Some(mut e) = pending.pop() {
            pending.append(&mut e.kind.take_children());
        }
    }
}

/// A pattern of a match row.
#[derive(Debug)]
pub struct Pattern {
    pub kind: PatternKind,
    pub span: Span,
}

#[derive(Debug)]
pub enum PatternKind {
    /// `_`, matches anything.
    Wild,
    /// A lowercase name, matches anything and binds it.
    Bind(Name),
    /// A constructor with one sub pattern per payload.
    Tag { name: Name, subs: Vec<Pattern> },
}

/// A function parameter or a record field.
#[derive(Debug)]
pub struct Param {
    pub name: Name,
    pub ty: Type,
    pub span: Span,
}

#[derive(Debug)]
pub struct VariantDecl {
    pub name: Name,
    pub payload: Vec<Type>,
    pub span: Span,
}

#[derive(Debug)]
pub struct RecordDecl {
    pub name: Name,
    pub fields: Vec<Param>,
    pub span: Span,
}

#[derive(Debug)]
pub struct SumDecl {
    pub name: Name,
    pub variants: Vec<VariantDecl>,
    pub span: Span,
}

/// `type Name = Base where pred`. `pred` is a Bool expression over the name `self`, typed as the
/// base.
#[derive(Debug)]
pub struct RefineDecl {
    pub name: Name,
    pub base: Type,
    pub pred: Expr,
    pub span: Span,
}

#[derive(Debug)]
pub enum TypeDecl {
    Record(RecordDecl),
    Sum(SumDecl),
    Refine(RefineDecl),
}

impl TypeDecl {
    pub fn name(&self) -> &Name {
        match self {
            TypeDecl::Record(d) => &d.name,
            TypeDecl::Sum(d) => &d.name,
            TypeDecl::Refine(d) => &d.name,
        }
    }

    pub fn span(&self) -> Span {
        match self {
            TypeDecl::Record(d) => d.span,
            TypeDecl::Sum(d) => d.span,
            TypeDecl::Refine(d) => d.span,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClauseKind {
    Requires,
    Ensures,
}

impl fmt::Display for ClauseKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            ClauseKind::Requires => "requires",
            ClauseKind::Ensures => "ensures",
        })
    }
}

#[derive(Debug)]
pub struct Clause {
    pub kind: ClauseKind,
    pub expr: Expr,
    pub span: Span,
}

/// What a row selects: a value, or a further body that is evaluated only when the row is
/// chosen. `line` is where that body starts, its first `when` row or its `match` line, and
/// messages name the body by it.
#[derive(Debug)]
pub enum RowResult {
    Expr(Expr),
    Body { line: u32, body: Body },
}

#[derive(Debug)]
pub struct WhenRow {
    pub guard: Expr,
    pub result: RowResult,
    pub span: Span,
}

/// One row of a match body, with one pattern per subject. The names its patterns bind are
/// visible in its result, also when that is a body.
#[derive(Debug)]
pub struct MatchRow {
    pub patterns: Vec<Pattern>,
    pub result: RowResult,
    pub span: Span,
}

/// The executable definition of a function, or of one of its rows. Exactly one row must apply
/// to every input that reaches the body.
#[derive(Debug)]
pub enum Body {
    /// Guarded rows. Exactly one guard must hold.
    When(Vec<WhenRow>),
    /// Subjects evaluated once and matched against every row. Exactly one row must match.
    Match {
        subjects: Vec<Expr>,
        rows: Vec<MatchRow>,
    },
}

impl Body {
    /// Every expression of the body and of the bodies under its rows, in source order: guards,
    /// subjects and results.
    pub fn exprs(&self) -> Vec<&Expr> {
        let mut out = Vec::new();
        self.collect(&mut out);
        out
    }

    fn collect<'a>(&'a self, out: &mut Vec<&'a Expr>) {
        let result = |result: &'a RowResult, out: &mut Vec<&'a Expr>| match result {
            RowResult::Expr(e) => out.push(e),
            RowResult::Body { body, .. } => body.collect(out),
        };
        match self {
            Body::When(rows) => {
                for row in rows {
                    out.push(&row.guard);
                    result(&row.result, out);
                }
            }
            Body::Match { subjects, rows } => {
                out.extend(subjects);
                for row in rows {
                    result(&row.result, out);
                }
            }
        }
    }
}

/// A function. Clauses keep source order, requires before ensures.
#[derive(Debug)]
pub struct Function {
    pub name: Name,
    pub params: Vec<Param>,
    pub ret: Type,
    pub clauses: Vec<Clause>,
    pub body: Body,
    pub span: Span,
}

/// A closed Bool expression that must evaluate to true.
#[derive(Debug)]
pub struct Example {
    pub expr: Expr,
    pub span: Span,
}

/// A parsed program. `source` is the parsed text, which diagnostics quote by span.
#[derive(Debug)]
pub struct Program {
    pub types: Vec<TypeDecl>,
    pub functions: Vec<Function>,
    pub examples: Vec<Example>,
    pub source: String,
}
