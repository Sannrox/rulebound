//! Static verification of contract programs through generated proof source.
//!
//! The program is translated to a self-contained proof source with no assumptions. Every
//! obligation the report lists is tagged in the generated text, so a failing line maps back
//! to a function and a source line. A program is reported proved only when the whole
//! generated source verifies. Any failure leaves every obligation unresolved. Examples are
//! concrete checks and belong to the runtime, so they are not translated.
//!
//! Reviewed proof companions built into the binary may add checked hints (see `hints`). A
//! companion applies when every function it names exists with the same generated signature.
//! Its added lines and declarations are new obligations. Generated lines stay verbatim, and
//! `emit` prints the exact source that `verify` checks, except for a program with an
//! unusable range test, which `emit` still prints and `verify` does not check.
//!
//! The backend is a separate program. It runs in a private directory under a time limit, and
//! nothing it did not say is taken as proved.
//!
//! A failure is reported in the terms of the source. An obligation the backend blamed says
//! why: the row of a result that breaks a guarantee, the measure that was tried for a
//! function not shown to end, and otherwise what the backend said (see `worded`). Every
//! other line names the obligations that failed and claims nothing about its own (see
//! `note`). The name of the backend, its exit code and its last line are never printed.
//!
//! A body under a row is translated inside the branch of that row: its guard variables, its
//! subjects and its two kinds of assertions stand there and nowhere else, so each is stated
//! under the conditions of the rows above it. Variables are named by the path of rows that
//! leads to them. Hints stay in front of the selection of the function's own body.
//!
//! `*`, `/` and `%` are the backend's own operators. The backend alone accepts every divisor
//! but zero, so an assertion that the divisor is positive stands in front of each division
//! and remainder, and only that assertion carries the rule against a negative divisor. It is
//! the one assertion without a tag and without a line of its own in the report. Like a read
//! out of range, it is a way the expression around it is not defined, so its failure is
//! blamed as that of a read in its place: on the guard, the subject, the clause or the
//! refinement it stands in, or on the reads of its function for the result of a row. It is
//! told apart by its reason (see `DIVISOR`). A divisor read from a list of refined elements
//! is first asserted to satisfy its type where nothing else says so. That assertion is
//! tagged like every other, and only its own failure is blamed on it (see `ELEMENT`).
//!
//! The translation proposes two things the backend then checks, and neither is assumed. The
//! measure of a recursive function is looked for among list lengths, countdowns and cursors
//! (see `measure`). A function that states a fact about a recursive function gets a lemma
//! with an empty body beside it and calls it, so the backend tries an induction for the fact
//! (see `Gen::states_fact`).
//!
//! `all` and `any` become quantifiers with the test inline. The backend instantiates a
//! quantifier only from certain terms and warns when it finds none, and a warning fails the
//! run. A range test without such a term is therefore found in the source and reported
//! before the backend runs (see `unusable`).

use std::collections::hash_map::RandomState;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::env;
use std::ffi::OsStr;
use std::fs;
use std::hash::{BuildHasher, Hasher};
use std::io::{self, Read};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{DirBuilderExt, PermissionsExt};
use std::os::unix::process::ExitStatusExt;
use std::path::{Component, Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::mpsc::{self, RecvTimeoutError, Sender};
use std::thread;
use std::time::{Duration, Instant};

use crate::hints::{self, Companion, HintError, is_digit, is_word, run_length};
use crate::model::{
    BinaryOp, Body, ClauseKind, Domain, Expr, ExprKind, Function, Int, Limit, Name, Pattern,
    PatternKind, Program, Quantifier, RowResult, Span, Stage, Type, TypeDecl, UnaryOp, VariantDecl,
};
use crate::text;

/// Seconds the backend may spend on one obligation.
const SECONDS: u32 = 20;
/// How long one whole backend run may take.
const TIMEOUT: Duration = Duration::from_secs(300);
/// A companion before lint: the name of its file and its text.
type Source<'a> = (&'a str, &'a str);
/// A companion with the text of the file of that name, so the two cannot differ.
macro_rules! reviewed {
    ($name:literal) => {
        ($name, include_str!(concat!("../proofs/", $name)))
    };
}
/// The reviewed companions, in name order. Each file under `proofs/` is listed here, and a
/// changed one takes a new build.
const COMPANIONS: [Source<'static>; 4] = [
    reviewed!("best.dfy"),
    reviewed!("nearest.dfy"),
    reviewed!("reachability.dfy"),
    reviewed!("roster.dfy"),
];
/// A backend installed next to the project. It is used when BACKEND names none.
const LOCAL_BACKEND: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/.tmp/spikes/cases/.local/backend"
);
/// The name an installed backend has on the search path.
const INSTALLED_BACKEND: &str = "dafny";
/// The version of the backend that all recorded evidence was gathered with. Change it only
/// together with a full replay under the new version.
const TESTED_VERSION: &str = "4.11.0";
/// How long the backend may take to name its version.
const VERSION_TIMEOUT: Duration = Duration::from_secs(10);
/// Where executables are looked up when no search path is set.
const DEFAULT_SEARCH: &str = "/bin:/usr/bin";
/// The name of the generated source inside the private directory.
const SOURCE_NAME: &str = "contract.dfy";
/// How many names are tried for a private directory before its parent is given up.
const NAME_ATTEMPTS: u32 = 100;
/// The longest pause between two looks at a backend that closed its output and is exiting.
const LONGEST_PAUSE: Duration = Duration::from_millis(50);

const PRELUDE: &str = "\
ghost predicate ordered(xs: seq<int>)
{
  forall i, j :: 0 <= i < j < |xs| ==> xs[i] <= xs[j]
}
";

/// Whether an obligation was discharged.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProofStatus {
    Proved,
    Unresolved,
}

/// One obligation of one function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Evidence {
    pub function: String,
    pub obligation: String,
    /// Source line of the obligation, or 0 when it has none.
    pub line: u32,
    pub status: ProofStatus,
    pub detail: String,
}

/// What kind of generated line an obligation sits on. Blame for a backend error depends on it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Role {
    Body,
    Termination,
    Assert,
    Requires,
    Ensures,
    /// The assertion that a divisor satisfies the type of its list. It stands inside an
    /// expression, so only its own failure is blamed on it and never another error of its
    /// line (see `ELEMENT`).
    Divisor,
}

/// One tagged obligation. Its position in the tag list is the number in its marker.
#[derive(Debug)]
struct Tag {
    function: Name,
    obligation: String,
    line: u32,
    role: Role,
}

/// One error the backend reported, with the lines of its related locations.
#[derive(Debug)]
struct BackendError {
    line: usize,
    message: String,
    related: Vec<usize>,
}

/// The proof backend or the system under it could not be used. The text says why.
#[derive(Debug)]
pub struct Unavailable(pub String);

fn untranslated(span: Span, message: impl Into<String>) -> Limit {
    Limit {
        stage: Stage::Translation,
        span,
        message: message.into(),
    }
}

fn untyped(span: Span) -> Limit {
    untranslated(
        span,
        "an expression has no static type, run the type checker first",
    )
}

/// Translates each item and joins the results.
fn joined<T>(
    items: impl IntoIterator<Item = T>,
    separator: &str,
    mut translate: impl FnMut(T) -> Result<String, Limit>,
) -> Result<String, Limit> {
    let mut parts = Vec::new();
    for item in items {
        parts.push(translate(item)?);
    }
    Ok(parts.join(separator))
}

// ---- Small syntax helpers ----

/// Names the obligations of one body. The body of a function needs no more than its
/// function. A body under a row is told apart by the line it starts on.
#[derive(Clone, Copy)]
enum Site {
    Function,
    Under(u32),
}

impl Site {
    /// What the name of an obligation says about where its rows are.
    fn text(self) -> String {
        match self {
            Site::Function => String::new(),
            Site::Under(line) => format!(" in the body at line {line}"),
        }
    }

    fn guard(self, row: usize) -> String {
        format!("guard of row {row}{} is defined", self.text())
    }

    fn subject(self, number: usize) -> String {
        format!("match subject {number}{} is defined", self.text())
    }

    fn patterns(self, row: usize) -> String {
        format!("patterns of row {row}{} are defined", self.text())
    }

    fn coverage(self) -> String {
        format!("every valid input hits a row{}", self.text())
    }

    fn disjoint(self, first: usize, second: usize) -> String {
        format!("rows {first} and {second}{} never both hit", self.text())
    }
}

/// What the results of all rows of a function are named by. A result has no obligation of
/// its own.
const RESULTS: &str = "reads, slices and calls are defined";

/// What the backend is told to say when it cannot show a divisor positive. The assertion in
/// front of a division carries this text, and it is the reason the report gives.
const DIVISOR: &str = "divisor might not be positive";
/// What the backend is told to say when it cannot show that a divisor read from a list
/// satisfies the type of the elements. `blame` knows the assertion by it.
const ELEMENT: &str = "divisor might not satisfy the type of its list";

/// True for a call of the built-in `min` or `max`. No function can have either name.
fn is_extremum(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Call { name, .. } if matches!(&**name, "min" | "max"))
}

fn is_name(e: &Expr, name: &str) -> bool {
    matches!(&e.kind, ExprKind::Name(found) if **found == *name)
}

fn literal(e: &Expr) -> Option<&Int> {
    match &e.kind {
        ExprKind::Int(value) => Some(value),
        _ => None,
    }
}

fn is_positive(value: &Int) -> bool {
    *value > Int::from(0_i64)
}

// ---- Termination measures ----

/// How one recursive call moves a term of the measure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Step {
    /// The term gets smaller.
    Down,
    /// The term keeps its value.
    Same,
    /// Nothing is known.
    Other,
}

/// A candidate term of a termination measure, over the parameter at position `at`.
#[derive(Clone, Copy, Debug)]
enum Term<'p> {
    /// The length of a list parameter, which a slice from a positive literal shortens, and so
    /// does a slice that ends a positive literal before the end, and so does a call of a
    /// function that ensures a result shorter than the list (see `shortens`).
    Length { at: usize, name: &'p str },
    /// An integer parameter counted down by a positive literal.
    Countdown { at: usize, name: &'p str },
    /// The distance of a cursor to the end of the unchanged list at position `list_at`.
    Cursor {
        at: usize,
        name: &'p str,
        list_at: usize,
        list: &'p str,
    },
}

impl Term<'_> {
    /// The term as the generated text states it.
    fn text(&self) -> String {
        match self {
            Term::Length { name, .. } => format!("|v_{name}|"),
            Term::Countdown { name, .. } => format!("v_{name}"),
            Term::Cursor { name, list, .. } => format!("|v_{list}| - v_{name}"),
        }
    }

    /// The term as the contract language writes it, for the report.
    fn source(&self) -> String {
        match self {
            Term::Length { name, .. } => format!("len({name})"),
            Term::Countdown { name, .. } => name.to_string(),
            Term::Cursor { name, list, .. } => format!("len({list}) - {name}"),
        }
    }

    /// How the recursive call `call` moves the term. `functions` are the functions of the
    /// program, whose clauses say what a call gives.
    fn step(&self, call: &Expr, functions: &[Function]) -> Step {
        let (Term::Length { at, name }
        | Term::Countdown { at, name }
        | Term::Cursor { at, name, .. }) = self;
        let Some(arg) = call.child(*at) else {
            return Step::Other;
        };
        if let Term::Cursor { list_at, list, .. } = self
            && !call.child(*list_at).is_some_and(|xs| is_name(xs, list))
        {
            return Step::Other;
        }
        if is_name(arg, name) {
            return Step::Same;
        }
        match (self, &arg.kind) {
            (Term::Length { .. }, ExprKind::Slice { list, start }) if is_name(list, name) => {
                match literal(start) {
                    Some(from) if is_positive(from) => Step::Down,
                    Some(_) => Step::Same,
                    None => Step::Other,
                }
            }
            (
                Term::Length { .. },
                ExprKind::Segment {
                    list,
                    start: None,
                    end,
                },
            ) if is_name(list, name) && cuts(end, name) => Step::Down,
            (Term::Length { .. }, ExprKind::Call { name: callee, args })
                if shortens(callee, args, name, functions) =>
            {
                Step::Down
            }
            (Term::Countdown { .. }, _) if shifts(arg, name, BinaryOp::Sub) => Step::Down,
            (Term::Cursor { .. }, _) if shifts(arg, name, BinaryOp::Add) => Step::Down,
            _ => Step::Other,
        }
    }
}

/// True for `name op k` with a positive literal k.
fn shifts(arg: &Expr, name: &str, wanted: BinaryOp) -> bool {
    matches!(&arg.kind, ExprKind::Binary { op, left, right }
        if *op == wanted && is_name(left, name) && literal(right).is_some_and(is_positive))
}

/// True for `len(xs) - k` with a positive literal k.
fn cuts(end: &Expr, xs: &str) -> bool {
    matches!(&end.kind, ExprKind::Binary { op: BinaryOp::Sub, left, right }
        if literal(right).is_some_and(is_positive) && is_len(left, xs))
}

/// True for `len(xs)`.
fn is_len(e: &Expr, xs: &str) -> bool {
    matches!(&e.kind, ExprKind::Call { name, args }
        if &**name == "len" && matches!(args.as_slice(), [list] if is_name(list, xs)))
}

/// True for a clause that says the result is strictly shorter than the list `xs`:
/// `len(result) < len(xs)`, `len(result) == len(xs) - k` or `len(result) + k == len(xs)` with
/// a positive literal k, each also with its two sides exchanged.
fn shorter(clause: &Expr, xs: &str) -> bool {
    let ExprKind::Binary { op, left, right } = &clause.kind else {
        return false;
    };
    let grown = |e: &Expr| {
        matches!(&e.kind, ExprKind::Binary { op: BinaryOp::Add, left, right }
            if is_len(left, "result") && literal(right).is_some_and(is_positive))
    };
    let equal =
        |a: &Expr, b: &Expr| (is_len(a, "result") && cuts(b, xs)) || (grown(a) && is_len(b, xs));
    match op {
        BinaryOp::Lt => is_len(left, "result") && is_len(right, xs),
        BinaryOp::Gt => is_len(right, "result") && is_len(left, xs),
        BinaryOp::Eq => equal(left, right) || equal(right, left),
        _ => false,
    }
}

/// True for a call `callee(.., xs, ..)` of a function of the program with an `ensures` clause
/// by which its result is strictly shorter than the parameter `xs` is passed for (see
/// `shorter`). This only proposes a measure. The clause is an obligation of `callee`, and the
/// backend checks the measure at the recursive call, so a clause that is misread or does not
/// hold costs a rejected measure and proves nothing.
fn shortens(callee: &str, args: &[Expr], xs: &str, functions: &[Function]) -> bool {
    let Some(g) = functions.iter().find(|g| *g.name == *callee) else {
        return false;
    };
    let ensures = || g.clauses.iter().filter(|c| c.kind == ClauseKind::Ensures);
    let passed = args.iter().zip(&g.params);
    passed
        .filter(|(arg, _)| is_name(arg, xs))
        .any(|(_, p)| ensures().any(|c| shorter(&c.expr, &p.name)))
}

/// True for `xs[cursor]` and `xs[cursor:]`.
fn reads(node: &Expr, xs: &str, cursor: &str) -> bool {
    matches!(&node.kind, ExprKind::Index { list, index: at } | ExprKind::Slice { list, start: at }
        if is_name(list, xs) && is_name(at, cursor))
}

/// Lexicographic measure chosen greedily from list lengths, countdowns and advancing
/// cursors. Returns no term when the calls fit no such shape, which leaves the choice to
/// the backend. `nodes` are the nodes of the body, `calls` its recursive calls and `functions`
/// the functions of the program.
fn measure<'p>(
    f: &'p Function,
    nodes: &[&Expr],
    calls: &[&Expr],
    functions: &[Function],
) -> Vec<Term<'p>> {
    let mut terms = Vec::new();
    for (at, p) in f.params.iter().enumerate() {
        let name = &*p.name;
        if p.ty.elem().is_some() {
            terms.push(Term::Length { at, name });
        } else if p.ty == Type::Int {
            for (list_at, q) in f.params.iter().enumerate() {
                if q.ty.elem().is_some() && nodes.iter().any(|n| reads(n, &q.name, name)) {
                    terms.push(Term::Cursor {
                        at,
                        name,
                        list_at,
                        list: &q.name,
                    });
                }
            }
            terms.push(Term::Countdown { at, name });
        }
    }
    let mut chosen: Vec<Term> = Vec::new();
    let mut pending = calls.to_vec();
    while !pending.is_empty() {
        let pick = terms.iter().find_map(|term| {
            let steps: Vec<Step> = pending
                .iter()
                .map(|call| term.step(call, functions))
                .collect();
            let fits = !steps.contains(&Step::Other) && steps.contains(&Step::Down);
            let taken = chosen.iter().any(|earlier| earlier.text() == term.text());
            (fits && !taken).then_some((*term, steps))
        });
        let Some((term, steps)) = pick else {
            return Vec::new();
        };
        chosen.push(term);
        let mut steps = steps.into_iter();
        pending.retain(|_| steps.next() != Some(Step::Down));
    }
    chosen
}

/// The terms of a measure in one line, each written by `write`.
fn listed<'p>(terms: &[Term<'p>], write: impl Fn(&Term<'p>) -> String) -> String {
    let written: Vec<String> = terms.iter().map(write).collect();
    written.join(", ")
}

/// Where the measure of a recursive function comes from. A function without one has none,
/// and the backend is left to find its own.
#[derive(Debug, PartialEq, Eq)]
enum Measure {
    /// The translation proposed it. The text is the measure in the contract language.
    Proposed(String),
    /// The named companion gave it.
    Companion(String),
}

// ---- Range tests the backend cannot use ----

/// True for the kinds of expression the backend takes as a term to instantiate a quantifier
/// with: an index, a slice, a call other than `min` and `max`, a membership in a list, a
/// product, a quotient, a remainder and a list, record or variant being built.
fn is_term(node: &Expr) -> bool {
    match &node.kind {
        ExprKind::List(_)
        | ExprKind::Record { .. }
        | ExprKind::Variant { .. }
        | ExprKind::With { .. }
        | ExprKind::Field { .. }
        | ExprKind::Index { .. }
        | ExprKind::Slice { .. }
        | ExprKind::Segment { .. } => true,
        ExprKind::Call { .. } => !is_extremum(node),
        ExprKind::Binary { op, .. } => matches!(
            op,
            BinaryOp::In | BinaryOp::NotIn | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Mod
        ),
        ExprKind::Int(_)
        | ExprKind::Bool(_)
        | ExprKind::Name(_)
        | ExprKind::Unary { .. }
        | ExprKind::Is { .. }
        | ExprKind::InRange { .. }
        | ExprKind::Quantified { .. } => false,
    }
}

/// How many constructors a pattern names. Each becomes one test in the translation.
fn constructors(pattern: &Pattern) -> usize {
    match &pattern.kind {
        PatternKind::Wild | PatternKind::Bind(_) => 0,
        PatternKind::Tag { subs, .. } => 1 + subs.iter().map(constructors).sum::<usize>(),
    }
}

/// The expressions of a body and of the bodies under its rows, each with the obligation that
/// names it and the line of that obligation.
fn obligated<'a>(body: &'a Body, site: Site, out: &mut Vec<(String, u32, &'a Expr)>) {
    let result = |result: &'a RowResult, line: u32, out: &mut Vec<_>| match result {
        RowResult::Expr(e) => out.push((RESULTS.to_string(), line, e)),
        RowResult::Body { line, body } => obligated(body, Site::Under(*line), out),
    };
    match body {
        Body::When(rows) => {
            for (i, w) in rows.iter().enumerate() {
                out.push((site.guard(i + 1), w.span.line, &w.guard));
                result(&w.result, w.span.line, out);
            }
        }
        Body::Match { subjects, rows } => {
            for (k, s) in subjects.iter().enumerate() {
                out.push((site.subject(k + 1), s.span.line, s));
            }
            for r in rows {
                result(&r.result, r.span.line, out);
            }
        }
    }
}

/// One unresolved item for every range test the backend cannot use, named by the clause or
/// the obligation of the body it stands in. Examples are not translated and not looked at.
fn unusable(program: &Program) -> Vec<Evidence> {
    let generator = Gen::new(program);
    let mut found = Vec::new();
    let mut scan = |owner: &Name, obligation: &str, line: u32, root: &Expr| {
        for node in root.walk() {
            if let ExprKind::Quantified {
                name,
                domain: Domain::Range { .. },
                test,
                ..
            } = &node.kind
                && !generator.instantiable(test, name)
            {
                found.push(Evidence {
                    function: owner.to_string(),
                    obligation: obligation.to_string(),
                    line,
                    status: ProofStatus::Unresolved,
                    detail: format!(
                        "the backend cannot use this range test. It needs {name} as an index, an argument or a factor in a term with no +, -, comparison or checked value in it"
                    ),
                });
            }
        }
    };
    for d in &program.types {
        if let TypeDecl::Refine(refine) = d {
            let obligation = "refinement predicate is defined";
            scan(&refine.name, obligation, refine.span.line, &refine.pred);
        }
    }
    for f in &program.functions {
        let (mut requires, mut ensures) = (0, 0);
        for c in &f.clauses {
            let number = match c.kind {
                ClauseKind::Requires => &mut requires,
                ClauseKind::Ensures => &mut ensures,
            };
            *number += 1;
            let obligation = format!("{} clause {number}", c.kind);
            scan(&f.name, &obligation, c.span.line, &c.expr);
        }
        // The result of a row is named by the obligation that covers every result, at the
        // line of its row.
        let mut parts = Vec::new();
        obligated(&f.body, Site::Function, &mut parts);
        for (obligation, line, root) in parts {
            scan(&f.name, &obligation, line, root);
        }
    }
    found
}

// ---- Translation ----

/// Builds the proof source and records one tag per obligation.
struct Gen<'p> {
    program: &'p Program,
    decls: HashMap<&'p str, &'p TypeDecl>,
    /// The declared types whose values carry a refinement somewhere inside.
    refined: HashSet<&'p str>,
    funcs: HashSet<&'p str>,
    ctors: HashMap<&'p str, &'p VariantDecl>,
    tags: Vec<Tag>,
    /// The companions whose hints each function got, in the order they applied.
    hinted: HashMap<Name, Vec<String>>,
    /// The measure of each recursive function and of each companion's own declarations, by
    /// the name of its owner marker. A recursive function that is missing has none.
    measures: HashMap<Name, Measure>,
    /// Where the result of every row stands in the generated text, by line counted from 1.
    places: Vec<Place>,
    /// Where the clause of every row of a stated fact stands in its lemma.
    clauses: Vec<Place>,
    /// The function, type or companion the next obligation belongs to.
    owner: Name,
    /// The number of the last fresh variable.
    count: u32,
    /// The binders around the expression being translated, innermost last. It is empty
    /// outside the test of a binder.
    bound: Vec<Bound>,
}

/// The name of a binder and the text a read of it stands for.
struct Bound {
    name: Name,
    text: String,
    /// The refined type of the elements when no assertion in front of the test says that the
    /// element satisfies it: the binder runs over a slice, which has the base type.
    unchecked: Option<Type>,
}

/// The lines the result of one row takes in the generated text. The backend names a result
/// by its line, so a failed guarantee can be reported with its row. While a body is being
/// translated the lines are counted from the first line of the text they stand in.
/// `Gen::body` turns them into lines of the whole text, and `attach` moves them with it.
/// The clause a row has in the lemma of a stated fact is kept the same way.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Place {
    /// The line the result starts on.
    first: usize,
    /// The line it ends on, which is the same unless a body stands under the row.
    last: usize,
    /// The number of the row in its body, counted from 1.
    row: usize,
    /// The source line of the row.
    line: u32,
}

impl Place {
    fn moved(&self, by: usize) -> Place {
        Place {
            first: self.first + by,
            last: self.last + by,
            ..self.clone()
        }
    }
}

/// How many lines the pieces take once they are joined by line feeds.
fn height(pieces: &[String]) -> usize {
    let breaks = |piece: &String| piece.matches('\n').count();
    pieces.iter().map(breaks).sum::<usize>() + pieces.len()
}

/// The translated result of one row.
struct Translated {
    text: String,
    /// The rows of the body under the row, counted from the first line of `text`.
    under: Vec<Place>,
}

/// The translated rows of one body.
#[derive(Default)]
struct Rows {
    /// The lines that bind the subjects and one Boolean per row, each an obligation.
    steps: Vec<String>,
    /// The variable that says whether a row applies, per row.
    names: Vec<String>,
    /// The translated result per row.
    outs: Vec<String>,
    /// The source line per row.
    lines: Vec<u32>,
    /// The rows of the body under each row, counted from the first line of its result.
    under: Vec<Vec<Place>>,
    /// The translated guard per row of a `when` body. A `match` body has none.
    guards: Vec<String>,
}

impl Rows {
    fn push(&mut self, name: String, out: Translated, line: u32) {
        self.names.push(name);
        self.outs.push(out.text);
        self.lines.push(line);
        self.under.push(out.under);
    }

    /// Where the result of every row stands, with the rows of the bodies under them, counted
    /// from the first line of the selection. A row under a row follows the row around it.
    fn places(&self) -> Vec<Place> {
        let mut found = Vec::new();
        let mut first = 0;
        let rows = self.outs.iter().zip(&self.lines).zip(&self.under);
        for (i, ((out, line), under)) in rows.enumerate() {
            let last = first + out.matches('\n').count();
            found.push(Place {
                first,
                last,
                row: i + 1,
                line: *line,
            });
            found.extend(under.iter().map(|inner| inner.moved(first)));
            first = last + 1;
        }
        found
    }

    /// The claims that the result of a `when` body of Boolean rows is true, one per row: its
    /// guard implies its result.
    fn claims(&self) -> impl Iterator<Item = String> {
        let rows = self.guards.iter().zip(&self.outs);
        rows.map(|(guard, result)| format!("({guard} ==> {result})"))
    }

    /// The lines that select the result of the one row that applies. The last row needs no
    /// test, since the assertions before the selection leave no other.
    fn selection(&self, depth: usize) -> Vec<String> {
        let pad = "  ".repeat(depth + 1);
        let last = self.outs.len().saturating_sub(1);
        let rows = self.names.iter().zip(&self.outs).enumerate();
        rows.map(|(i, (guard, result))| {
            if i < last {
                format!("{pad}if {guard} then {result} else")
            } else {
                format!("{pad}{result}")
            }
        })
        .collect()
    }
}

/// The declared types whose values carry a refinement somewhere inside. Types may be declared
/// in any order, so the search repeats until it finds no further one.
fn refined_types(program: &Program) -> HashSet<&str> {
    fn carries(ty: &Type, refined: &HashSet<&str>) -> bool {
        match ty {
            Type::List(elem) => carries(elem, refined),
            Type::Named(name) => refined.contains(&**name),
            Type::Int | Type::Bool | Type::Multiset(_) | Type::Applied(..) => false,
        }
    }
    let mut refined = HashSet::new();
    loop {
        let before = refined.len();
        for d in &program.types {
            let found = match d {
                TypeDecl::Refine(_) => true,
                TypeDecl::Record(record) => record.fields.iter().any(|f| carries(&f.ty, &refined)),
                TypeDecl::Sum(sum) => (sum.variants.iter())
                    .flat_map(|v| &v.payload)
                    .any(|ty| carries(ty, &refined)),
            };
            if found {
                refined.insert(&**d.name());
            }
        }
        if refined.len() == before {
            return refined;
        }
    }
}

impl<'p> Gen<'p> {
    fn new(program: &'p Program) -> Gen<'p> {
        let sums = program.types.iter().filter_map(|d| match d {
            TypeDecl::Sum(sum) => Some(sum),
            TypeDecl::Record(_) | TypeDecl::Refine(_) => None,
        });
        Gen {
            program,
            decls: program.types.iter().map(|d| (&**d.name(), d)).collect(),
            refined: refined_types(program),
            funcs: program.functions.iter().map(|f| &*f.name).collect(),
            ctors: sums
                .flat_map(|sum| &sum.variants)
                .map(|v| (&*v.name, v))
                .collect(),
            tags: Vec::new(),
            hinted: HashMap::new(),
            measures: HashMap::new(),
            places: Vec::new(),
            clauses: Vec::new(),
            owner: Name::from("<program>"),
            count: 0,
            bound: Vec::new(),
        }
    }

    // ---- bookkeeping ----

    /// Registers an obligation and returns the marker placed on its line.
    fn mark(&mut self, obligation: impl Into<String>, line: u32, role: Role) -> String {
        self.tags.push(Tag {
            function: self.owner.clone(),
            obligation: obligation.into(),
            line,
            role,
        });
        format!("/*#{}*/", self.tags.len() - 1)
    }

    fn fresh(&mut self, stem: &str) -> String {
        self.count += 1;
        format!("{stem}{}", self.count)
    }

    fn render(&mut self) -> Result<String, Limit> {
        let program = self.program;
        let head = self.mark("generated code verifies without assumptions", 1, Role::Body);
        let mut out = vec![
            format!("// Generated proof obligations, no assumptions. {head}"),
            PRELUDE.to_string(),
        ];
        self.type_lines(&mut out)?;
        for f in &program.functions {
            self.function(f, &mut out)?;
        }
        Ok(out.join("\n") + "\n")
    }

    // ---- types ----

    /// The backend's type for a source type. A refinement is its base, and its predicate is
    /// stated wherever a value of it appears.
    fn dty(&self, ty: &Type, span: Span) -> Result<String, Limit> {
        let unknown = || untranslated(span, format!("type {ty} has no translation"));
        Ok(match ty {
            Type::Int => "int".to_string(),
            Type::Bool => "bool".to_string(),
            Type::List(elem) => format!("seq<{}>", self.dty(elem, span)?),
            Type::Multiset(elem) => format!("multiset<{}>", self.dty(elem, span)?),
            Type::Named(name) => match self.decls.get(&**name).ok_or_else(unknown)? {
                TypeDecl::Refine(refine) => self.dty(&refine.base, span)?,
                TypeDecl::Record(_) | TypeDecl::Sum(_) => format!("T_{name}"),
            },
            Type::Applied(..) => return Err(unknown()),
        })
    }

    /// True when values of the type carry a refinement somewhere inside.
    fn needs(&self, ty: &Type) -> bool {
        match ty {
            Type::List(elem) => self.needs(elem),
            Type::Named(name) => self.refined.contains(&**name),
            Type::Int | Type::Bool | Type::Multiset(_) | Type::Applied(..) => false,
        }
    }

    /// Boolean text saying that the atomic expression `e` satisfies every refinement of `ty`,
    /// or nothing when the type carries none.
    fn valid(&mut self, ty: &Type, e: &str) -> Option<String> {
        if !self.needs(ty) {
            return None;
        }
        Some(match ty {
            Type::List(elem) => {
                let i = self.fresh("i");
                let inner = self.valid(elem, &format!("{e}[{i}]"))?;
                format!("(forall {i}: int :: 0 <= {i} < |{e}| ==> {inner})")
            }
            Type::Int | Type::Bool | Type::Multiset(_) | Type::Named(_) | Type::Applied(..) => {
                format!("V_{ty}({e})")
            }
        })
    }

    fn alternative(&self, v: &VariantDecl) -> Result<String, Limit> {
        if v.payload.is_empty() {
            return Ok(format!("C_{}", v.name));
        }
        let cols = joined(v.payload.iter().enumerate(), ", ", |(i, t)| {
            Ok(format!("a_{}_{i}: {}", v.name, self.dty(t, v.span)?))
        })?;
        Ok(format!("C_{}({cols})", v.name))
    }

    fn type_lines(&mut self, out: &mut Vec<String>) -> Result<(), Limit> {
        let program = self.program;
        for d in &program.types {
            match d {
                TypeDecl::Record(record) => {
                    let cols = joined(&record.fields, ", ", |f| {
                        Ok(format!("d_{}: {}", f.name, self.dty(&f.ty, f.span)?))
                    })?;
                    out.push(format!("datatype T_{0} = C_{0}({cols})", record.name));
                }
                TypeDecl::Sum(sum) => {
                    let alternatives = joined(&sum.variants, " | ", |v| self.alternative(v))?;
                    out.push(format!("datatype T_{} = {alternatives}", sum.name));
                }
                TypeDecl::Refine(_) => {}
            }
        }
        for d in &program.types {
            if self.refined.contains(&**d.name()) {
                self.predicate(d, out)?;
            }
        }
        Ok(())
    }

    /// One validity predicate per type that carries a refinement.
    fn predicate(&mut self, d: &TypeDecl, out: &mut Vec<String>) -> Result<(), Limit> {
        let name = d.name();
        self.owner = name.clone();
        let mut parts = Vec::new();
        let params = match d {
            TypeDecl::Refine(refine) => {
                let params = format!("v_self: {}", self.dty(&refine.base, refine.span)?);
                parts.extend(self.valid(&refine.base, "v_self"));
                parts.push(self.ex(&refine.pred)?);
                params
            }
            TypeDecl::Record(record) => {
                for f in &record.fields {
                    parts.extend(self.valid(&f.ty, &format!("v.d_{}", f.name)));
                }
                format!("v: T_{name}")
            }
            TypeDecl::Sum(sum) => {
                for x in &sum.variants {
                    let mut checks = Vec::new();
                    for (i, t) in x.payload.iter().enumerate() {
                        checks.extend(self.valid(t, &format!("v.a_{}_{i}", x.name)));
                    }
                    if !checks.is_empty() {
                        parts.push(format!("(v.C_{}? ==> {})", x.name, checks.join(" && ")));
                    }
                }
                format!("v: T_{name}")
            }
        };
        let tag = self.mark("refinement predicate is defined", d.span().line, Role::Body);
        out.push(format!(
            "/*@{name}*/ {tag} ghost predicate V_{name}({params})"
        ));
        out.push("{".to_string());
        out.push(format!("  {}", parts.join(" && ")));
        out.push("}".to_string());
        Ok(())
    }

    // ---- functions ----

    fn function(&mut self, f: &Function, out: &mut Vec<String>) -> Result<(), Limit> {
        self.owner = f.name.clone();
        let line = f.span.line;
        let params = joined(&f.params, ", ", |p| {
            Ok(format!("v_{}: {}", p.name, self.dty(&p.ty, p.span)?))
        })?;
        let ret = self.dty(&f.ret, f.span)?;
        // The measure and the list hints look at the rows of every level.
        let nodes: Vec<&Expr> = f.body.exprs().into_iter().flat_map(Expr::walk).collect();
        let calls: Vec<&Expr> = nodes
            .iter()
            .copied()
            .filter(|n| matches!(&n.kind, ExprKind::Call { name, .. } if *name == f.name))
            .collect();
        let terms = measure(f, &nodes, &calls, &self.program.functions);
        let measure = listed(&terms, Term::text);
        if !terms.is_empty() {
            let proposed = Measure::Proposed(listed(&terms, Term::source));
            self.measures.insert(f.name.clone(), proposed);
        }
        let stop = if calls.is_empty() {
            String::new()
        } else {
            self.mark("termination", line, Role::Termination)
        };
        // A function without a chosen measure carries the termination marker on its header.
        let inline = if measure.is_empty() { &*stop } else { "" };
        let body = self.mark(RESULTS, line, Role::Body);
        out.push(format!(
            "/*@{0}*/ {body} {inline} ghost function f_{0}({params}): (v_result: {ret})",
            f.name
        ));
        // What a caller establishes. The lemma of a stated fact requires the same.
        let mut required = Vec::new();
        for p in &f.params {
            if let Some(check) = self.valid(&p.ty, &format!("v_{}", p.name)) {
                let label = format!("callers pass a valid {}", p.name);
                let tag = self.mark(label, p.span.line, Role::Requires);
                out.push(format!("  {tag} requires {check}"));
                required.push(check);
            }
        }
        let clauses = |kind| f.clauses.iter().filter(move |c| c.kind == kind);
        for (k, c) in clauses(ClauseKind::Requires).enumerate() {
            let label = format!("callers establish requires clause {}", k + 1);
            let tag = self.mark(label, c.span.line, Role::Requires);
            let text = self.ex(&c.expr)?;
            out.push(format!("  {tag} requires {text}"));
            required.push(text);
        }
        if let Some(check) = self.valid(&f.ret, "v_result") {
            let tag = self.mark("result satisfies the return type", line, Role::Ensures);
            out.push(format!("  {tag} ensures {check}"));
        }
        let fact = calls.is_empty() && self.states_fact(f);
        // The marker of the clause `ensures result` of a stated fact.
        let mut stated = None;
        for (k, c) in clauses(ClauseKind::Ensures).enumerate() {
            let label = format!("ensures clause {}", k + 1);
            let tag = self.mark(label, c.span.line, Role::Ensures);
            out.push(format!("  {tag} ensures {}", self.ex(&c.expr)?));
            if fact && stated.is_none() && is_name(&c.expr, "result") {
                stated = Some(tag);
            }
        }
        if !measure.is_empty() {
            out.push(format!("  {stop} decreases {measure}"));
        }
        out.push("{".to_string());
        let call = stated.as_ref().map(|_| {
            let arguments: Vec<String> = f.params.iter().map(|p| format!("v_{}", p.name)).collect();
            format!("  fact_{}({});", f.name, arguments.join(", "))
        });
        let rows = self.body(f, &nodes, call, out)?;
        out.push("}".to_string());
        if let Some(tag) = stated {
            // The fact as a lemma with an empty body, which the backend proves by its own
            // induction or reports. It has one clause per row. Each carries the marker of
            // `ensures result` and its place is kept, so a failure is reported there with
            // the row. The header is fixed text around the name and the parameters, so no
            // attribute can switch its verification off.
            out.push(format!("/*@{0}*/ lemma fact_{0}({params})", f.name));
            out.extend(required.iter().map(|text| format!("  requires {text}")));
            for (i, claim) in rows.claims().enumerate() {
                let at = height(out) + 1;
                self.clauses.push(Place {
                    first: at,
                    last: at,
                    row: i + 1,
                    line: rows.lines[i],
                });
                out.push(format!("  {tag} ensures {claim}"));
            }
            out.push("{".to_string());
            out.push("}".to_string());
        }
        Ok(())
    }

    /// True for a function that states a fact about a recursive function: it returns Bool,
    /// has the clause `ensures result`, selects by `when` rows that each result in an
    /// expression, and reaches a function that calls itself through its own body and the
    /// bodies of the functions it calls. The caller has made sure that it does not call
    /// itself. The backend tries no induction for the clause of such a function, since the
    /// function does not recur, so the translation states the fact as a lemma beside it.
    ///
    /// A `match` body and a body under a row are left alone: their claim would repeat the
    /// bindings and the assertions of the body inside a clause.
    ///
    /// The lemma names only what the function names, and only the function calls it. The
    /// checker admits no cycle of calls but a function that calls itself, and this function
    /// does not, so nothing the lemma names can reach the function and the lemma with it.
    fn states_fact(&self, f: &Function) -> bool {
        let flat = matches!(&f.body, Body::When(rows)
            if rows.iter().all(|row| matches!(row.result, RowResult::Expr(_))));
        let mut ensures = f.clauses.iter().filter(|c| c.kind == ClauseKind::Ensures);
        if f.ret != Type::Bool || !flat || !ensures.any(|c| is_name(&c.expr, "result")) {
            return false;
        }
        let functions = &self.program.functions;
        let mut seen: Vec<&Function> = Vec::new();
        let mut pending = vec![f];
        while let Some(g) = pending.pop() {
            for node in g.body.exprs().into_iter().flat_map(Expr::walk) {
                let ExprKind::Call { name, .. } = &node.kind else {
                    continue;
                };
                if *name == g.name {
                    return true;
                }
                let called = functions.iter().find(|h| h.name == *name);
                if let Some(h) = called
                    && !seen.iter().any(|known| known.name == h.name)
                {
                    seen.push(h);
                    pending.push(h);
                }
            }
        }
        false
    }

    /// One bound guard or subject, with the obligation that it is defined.
    fn bind(&mut self, pad: &str, var: &str, text: &str, line: u32, label: String) -> String {
        let tag = self.mark(label, line, Role::Assert);
        format!("{pad}var {var} := {text}; {tag}")
    }

    /// Binds the guards or the subjects and patterns of a body and translates the result of
    /// every row. `path` names the rows chosen above the body, so the variables of a body
    /// under a row do not shadow those around it: `g1_0` is the first row of the body under
    /// the second row. `depth` counts the bodies around this one and sets the indentation.
    fn rows(&mut self, body: &Body, site: Site, path: &str, depth: usize) -> Result<Rows, Limit> {
        let pad = "  ".repeat(depth + 1);
        let mut found = Rows::default();
        match body {
            Body::When(rows) => {
                for (i, w) in rows.iter().enumerate() {
                    let guard = self.ex(&w.guard)?;
                    let var = format!("g{path}{i}");
                    found
                        .steps
                        .push(self.bind(&pad, &var, &guard, w.span.line, site.guard(i + 1)));
                    found.guards.push(guard);
                    let result = self.result(&w.result, "", &format!("{path}{i}_"), depth)?;
                    found.push(var, result, w.span.line);
                }
            }
            Body::Match { subjects, rows } => {
                for (k, s) in subjects.iter().enumerate() {
                    let subject = self.ex(s)?;
                    let var = format!("s{path}{k}");
                    found.steps.push(self.bind(
                        &pad,
                        &var,
                        &subject,
                        s.span.line,
                        site.subject(k + 1),
                    ));
                }
                for (i, r) in rows.iter().enumerate() {
                    let (mut tests, mut lets) = (Vec::new(), Vec::new());
                    for (k, p) in r.patterns.iter().enumerate() {
                        self.pattern(p, &format!("s{path}{k}"), &mut tests, &mut lets)?;
                    }
                    let test = if tests.is_empty() {
                        "true".to_string()
                    } else {
                        tests.join(" && ")
                    };
                    let var = format!("g{path}{i}");
                    found.steps.push(self.bind(
                        &pad,
                        &var,
                        &test,
                        r.span.line,
                        site.patterns(i + 1),
                    ));
                    let lets = lets.join(" ");
                    let result = self.result(&r.result, &lets, &format!("{path}{i}_"), depth)?;
                    found.push(var, result, r.span.line);
                }
            }
        }
        Ok(found)
    }

    /// The result of a row after the bindings `lets` of its patterns: an expression, or the
    /// selection of the body under the row. That body is translated inside the branch of its
    /// row, so its guards, subjects and assertions are stated only for the inputs that reach
    /// it. Outside the branch a guard or a subject that relies on the row would be undefined.
    fn result(
        &mut self,
        result: &RowResult,
        lets: &str,
        path: &str,
        depth: usize,
    ) -> Result<Translated, Limit> {
        let (line, under) = match result {
            RowResult::Expr(e) => {
                let value = self.ex(e)?;
                let text = if lets.is_empty() {
                    value
                } else {
                    format!("({lets} {value})")
                };
                return Ok(Translated {
                    text,
                    under: Vec::new(),
                });
            }
            RowResult::Body { line, body } => (*line, body),
        };
        let site = Site::Under(line);
        let rows = self.rows(under, site, path, depth + 1)?;
        let mut lines = rows.steps.clone();
        lines.extend(self.exactly_one(&rows, site, line, depth + 1));
        // The selection follows these lines and the line that opens the result.
        let start = 1 + height(&lines);
        lines.extend(rows.selection(depth + 1));
        let pad = "  ".repeat(depth + 1);
        Ok(Translated {
            text: format!("({lets}\n{}\n{pad})", lines.join("\n")),
            under: rows.places().iter().map(|row| row.moved(start)).collect(),
        })
    }

    /// The assertions that at least one row of a body applies and that no two do.
    fn exactly_one(&mut self, rows: &Rows, site: Site, line: u32, depth: usize) -> Vec<String> {
        let pad = "  ".repeat(depth + 1);
        let names = &rows.names;
        let tag = self.mark(site.coverage(), line, Role::Assert);
        let mut out = vec![format!("{pad}assert {}; {tag}", names.join(" || "))];
        for j in 0..names.len() {
            for i in 0..j {
                let label = site.disjoint(i + 1, j + 1);
                let tag = self.mark(label, rows.lines[j], Role::Assert);
                out.push(format!(
                    "{pad}assert !({} && {}); {tag}",
                    names[i], names[j]
                ));
            }
        }
        out
    }

    /// Binds every guard first so each is checked for definedness, then asserts that exactly
    /// one row applies, then selects the chosen result. `call` is the line that calls the
    /// lemma of a stated fact. It stands in front of the selection, where the fact holds for
    /// the result of every row. Returns the rows without the lines that bind them.
    fn body(
        &mut self,
        f: &Function,
        nodes: &[&Expr],
        call: Option<String>,
        out: &mut Vec<String>,
    ) -> Result<Rows, Limit> {
        let mut rows = self.rows(&f.body, Site::Function, "", 0)?;
        if rows.names.is_empty() {
            return Err(untranslated(f.span, "function has no rows"));
        }
        let line = f.span.line;
        // Checked hint: the first element of a nonempty list parameter is valid, empty lists
        // are exempt.
        for p in &f.params {
            if let Some(elem) = p.ty.elem()
                && let Some(ok) = self.valid(elem, &format!("v_{}[0]", p.name))
            {
                let label = format!("first element of {} is valid (checked hint)", p.name);
                let tag = self.mark(label, line, Role::Assert);
                out.push(format!("  assert |v_{}| > 0 ==> {ok}; {tag}", p.name));
            }
        }
        out.append(&mut rows.steps);
        out.extend(self.exactly_one(&rows, Site::Function, line, 0));
        self.decompositions(f, nodes, out);
        out.extend(call);
        // The lines so far are joined by line feeds, so the selection starts on the next one.
        let start = height(out) + 1;
        let places = rows.places();
        self.places
            .extend(places.iter().map(|row| row.moved(start)));
        out.extend(rows.selection(0));
        Ok(rows)
    }

    /// Checked head and tail decomposition for list parameters read at zero and sliced from
    /// one, in the body or in a clause.
    fn decompositions(&mut self, f: &Function, nodes: &[&Expr], out: &mut Vec<String>) {
        let clauses = f.clauses.iter().flat_map(|c| c.expr.walk());
        let (mut heads, mut tails) = (BTreeSet::new(), BTreeSet::new());
        for node in nodes.iter().copied().chain(clauses) {
            let (ExprKind::Index { list, index: at } | ExprKind::Slice { list, start: at }) =
                &node.kind
            else {
                continue;
            };
            let (ExprKind::Name(name), Some(at)) = (&list.kind, literal(at)) else {
                continue;
            };
            match &node.kind {
                ExprKind::Index { .. } if at.is_zero() => heads.insert(&**name),
                ExprKind::Slice { .. } if *at == Int::from(1_i64) => tails.insert(&**name),
                _ => false,
            };
        }
        let is_list = |name: &str| {
            let mut named = f.params.iter().filter(|p| *p.name == *name);
            named.any(|p| p.ty.elem().is_some())
        };
        for name in heads.intersection(&tails).filter(|name| is_list(name)) {
            let label = format!("head and tail decomposition of {name} (checked hint)");
            let tag = self.mark(label, f.span.line, Role::Assert);
            out.push(format!(
                "  assert |v_{name}| > 0 ==> v_{name} == [v_{name}[0]] + v_{name}[1..]; {tag}"
            ));
        }
    }

    /// Collects tag tests and bindings. A payload is projected only after its tag test.
    fn pattern(
        &self,
        p: &Pattern,
        subject: &str,
        tests: &mut Vec<String>,
        lets: &mut Vec<String>,
    ) -> Result<(), Limit> {
        match &p.kind {
            PatternKind::Wild => {}
            PatternKind::Bind(name) => lets.push(format!("var v_{name} := {subject};")),
            PatternKind::Tag { name, subs } => {
                let declared = self.ctors.get(&**name);
                if !declared.is_some_and(|v| v.payload.len() == subs.len()) {
                    let message = format!("pattern {name} does not match a declared variant");
                    return Err(untranslated(p.span, message));
                }
                tests.push(format!("{subject}.C_{name}?"));
                for (i, sub) in subs.iter().enumerate() {
                    self.pattern(sub, &format!("{subject}.a_{name}_{i}"), tests, lets)?;
                }
            }
        }
        Ok(())
    }

    // ---- range tests the backend cannot use ----

    /// True when the test of a range binder gives the backend a term to instantiate the
    /// quantifier with. Without one the backend warns, which fails the whole run. A term is
    /// an expression of one of the kinds of `is_term` that reads the bound name as a direct
    /// part and that the backend can use whole (see `usable`). The name inside a comparison,
    /// `+`, `-`, a minus sign, `min`, `max` or the ends of a range gives none.
    ///
    /// Measured against the backend on 1928 tests, the rule never calls a test unusable
    /// that the backend takes and lets none through that it refuses. The recorded cases
    /// `t.collection.unusable.missed` and `t.collection.unusable.missed.checked_read` hold
    /// a call and a read that only the question about the whole term finds.
    fn instantiable(&self, test: &Expr, name: &str) -> bool {
        // Every expression of the test with the names bound between the test and it.
        let mut pending: Vec<(&Expr, Vec<&Name>)> = vec![(test, Vec::new())];
        while let Some((node, inner)) = pending.pop() {
            let reads = node.children().any(|operand| is_name(operand, name));
            if reads && is_term(node) && self.usable(node, &inner) {
                return true;
            }
            let mut parts: Vec<&Expr> = node.children().collect();
            if let ExprKind::Quantified { name: bound, .. } = &node.kind
                && let Some(test) = parts.pop()
            {
                // The ends or the list of an inner binder stand outside its test.
                let mut under = inner.clone();
                under.push(bound);
                pending.push((test, under));
            }
            pending.extend(parts.into_iter().map(|part| (part, inner.clone())));
        }
        false
    }

    /// True when the backend can instantiate with the term `node`: nothing in it spoils it
    /// (see `spoils`), and it reads no name of `inner`, the binders between the test and the
    /// term. A term that reads such a name exists only under that binder.
    fn usable(&self, node: &Expr, inner: &[&Name]) -> bool {
        let mut parts = node.walk().into_iter().skip(1);
        parts.all(|part| {
            let bound = matches!(&part.kind, ExprKind::Name(read) if inner.contains(&read));
            !bound && !self.spoils(part)
        })
    }

    /// True when the backend takes no term with `part` somewhere inside it. That is so for
    /// what the translation states with a comparison, a connective, a negation, a sum, a
    /// difference, a quantifier or an assertion: `+` and `-` on integers, a minus sign on
    /// anything but a literal, `min` and `max`, a comparison, `not`, `and`, `or`, `implies`,
    /// a range test, `all` and `any`, a division or remainder whose divisor is asserted
    /// positive, a read of a refined element and a built value of a refined type, which are
    /// asserted to satisfy their types, and a test with `is` that is negated or names more
    /// than one constructor. With `not in` inside a term the backend fails as a whole.
    /// A product, a division by a positive literal, a membership in a list, a call, a read, a
    /// slice, a list being built or joined and a literal spoil nothing.
    fn spoils(&self, part: &Expr) -> bool {
        match &part.kind {
            ExprKind::Unary {
                op: UnaryOp::Not, ..
            } => true,
            ExprKind::Unary {
                op: UnaryOp::Neg,
                operand,
            } => literal(operand).is_none(),
            ExprKind::Binary { op, right, .. } => match op {
                // `+` also joins two lists, which is a call for the backend.
                BinaryOp::Add => part.ty() == Some(&Type::Int),
                BinaryOp::Div | BinaryOp::Mod => !literal(right).is_some_and(is_positive),
                BinaryOp::Mul | BinaryOp::In => false,
                BinaryOp::Sub
                | BinaryOp::Eq
                | BinaryOp::Ne
                | BinaryOp::Lt
                | BinaryOp::Le
                | BinaryOp::Gt
                | BinaryOp::Ge
                | BinaryOp::NotIn
                | BinaryOp::And
                | BinaryOp::Or
                | BinaryOp::Implies => true,
            },
            ExprKind::InRange { .. } | ExprKind::Quantified { .. } => true,
            ExprKind::Is {
                pattern, negated, ..
            } => *negated || constructors(pattern) > 1,
            ExprKind::Call { .. } => is_extremum(part),
            // Inside the test of a binder a read by position is checked (see `element`).
            ExprKind::Index { list, .. } => {
                let elem = list.ty().and_then(|ty| ty.declared_elem(&self.decls));
                elem.is_some_and(|elem| self.needs(elem))
            }
            ExprKind::Record { .. } | ExprKind::Variant { .. } | ExprKind::With { .. } => {
                part.ty().is_some_and(|ty| self.needs(ty))
            }
            ExprKind::Int(_)
            | ExprKind::Bool(_)
            | ExprKind::Name(_)
            | ExprKind::List(_)
            | ExprKind::Field { .. }
            | ExprKind::Slice { .. }
            | ExprKind::Segment { .. } => false,
        }
    }

    // ---- expressions ----

    /// Wraps a construction or update with an assertion that the value satisfies its type.
    fn checked(&mut self, build: String, e: &Expr) -> Result<String, Limit> {
        let Some(ty) = e.ty() else {
            return Err(untyped(e.span));
        };
        let var = self.fresh("c");
        let Some(check) = self.valid(ty, &var) else {
            return Ok(build);
        };
        let tag = self.mark(
            "value built here satisfies its type",
            e.span.line,
            Role::Assert,
        );
        Ok(format!(
            "(var {var} := {build}; assert {check}; {tag} {var})"
        ))
    }

    /// The text of a checked assertion that the list element `value` satisfies the refinements
    /// of its type `ty`, to stand in front of what uses the element. Nothing when the type
    /// carries none. A test that needs a consequence of the refinement, such as a call that
    /// takes the base of the element type, is not shown defined without it. The recorded case
    /// `t.collection.refined.2` fails when it is left out.
    fn asserted(&mut self, ty: &Type, value: &str, line: u32) -> Option<String> {
        let check = self.valid(ty, value)?;
        let tag = self.mark("element satisfies its type", line, Role::Assert);
        Some(format!("assert {check}; {tag} "))
    }

    /// A list element read by position inside the test of a binder: the value, followed by a
    /// checked assertion that it satisfies the refinements of its type `ty`. Only the value
    /// when the type carries none, which is asked first so that it takes no fresh name.
    fn element(&mut self, read: String, ty: &Type, line: u32) -> String {
        if !self.needs(ty) {
            return read;
        }
        let var = self.fresh("c");
        let front = self.asserted(ty, &var, line).unwrap_or_default();
        format!("(var {var} := {read}; {front}{var})")
    }

    /// Translates the test of a binder with its name standing for `text`. The test starts with
    /// the checked assertion `front` when there is one (see `asserted`).
    fn tested(
        &mut self,
        name: &Name,
        text: String,
        front: Option<String>,
        unchecked: Option<&Type>,
        test: &Expr,
    ) -> Result<String, Limit> {
        self.bound.push(Bound {
            name: name.clone(),
            text,
            unchecked: unchecked.cloned(),
        });
        let test = self.ex(test);
        self.bound.pop();
        Ok(match front {
            Some(front) => format!("({front}{})", test?),
            None => test?,
        })
    }

    /// Translates `all` and `any`, with the test inline. A range quantifies over its integers.
    /// `all` over a list quantifies over positions and reads the element there. `any` over a
    /// list is the disjunction of two equal statements, one over positions and one over the
    /// elements. A test that reads the name of a list binder starts with a checked assertion
    /// that the element satisfies the refinements of its type.
    ///
    /// `any` needs both statements, since the backend proves some programs from one only. The
    /// recorded case `t.collection.any.2` needs the one over positions and
    /// `variants.06_access_policy.prove` the one over elements, so either case fails when its
    /// statement is removed.
    ///
    /// The backend instantiates a quantifier only from terms that hold its variable and no
    /// arithmetic, comparison or checked assertion. Three choices keep such terms available.
    /// The refinement of the element is asserted once in front of the test and not at each
    /// read of the name. A list that is not a name of the function is bound to a variable
    /// first, since it would otherwise stand inside every term that reads an element. And a
    /// test that never reads its name quantifies over the elements only, since it has no read
    /// of a position.
    fn quantified(
        &mut self,
        quantifier: Quantifier,
        name: &Name,
        domain: &Domain,
        test: &Expr,
    ) -> Result<String, Limit> {
        let var = format!("v_{name}");
        let (word, joint) = match quantifier {
            Quantifier::All => ("forall", "==>"),
            Quantifier::Any => ("exists", "&&"),
        };
        let list = match domain {
            Domain::Range { low, high } => {
                let (low, high) = (self.ex(low)?, self.ex(high)?);
                let test = self.tested(name, var.clone(), None, None, test)?;
                return Ok(format!(
                    "({word} {var}: int :: {low} <= {var} < {high} {joint} {test})"
                ));
            }
            Domain::List(list) => list,
        };
        let declared = list.ty().ok_or_else(|| untyped(list.span))?;
        let elem = declared
            .declared_elem(&self.decls)
            .ok_or_else(|| untyped(list.span))?;
        // A slice has the base type of its list, so its elements are covered by no assertion.
        let unchecked = self
            .source_elem(list)
            .filter(|_| !self.needs(elem))
            .cloned();
        let unchecked = unchecked.as_ref();
        let xs = self.ex(list)?;
        let named = matches!(&list.kind, ExprKind::Name(name)
            if !self.bound.iter().any(|bound| bound.name == *name));
        let (binding, xs) = if named {
            (String::new(), xs)
        } else {
            let held = self.fresh("list");
            (format!("var {held} := {xs}; "), held)
        };
        let reads = test.walk().into_iter().any(|node| is_name(node, name));
        let over_elements = |this: &mut Self| -> Result<String, Limit> {
            let ty = this.dty(elem, list.span)?;
            let front = if reads {
                this.asserted(elem, &var, list.span.line)
            } else {
                None
            };
            let test = this.tested(name, var.clone(), front, unchecked, test)?;
            Ok(format!(
                "{word} {var}: {ty} :: {var} in {xs} {joint} {test}"
            ))
        };
        if !reads {
            return Ok(format!("({binding}{})", over_elements(self)?));
        }
        let at = self.fresh("k");
        let read = format!("{xs}[{at}]");
        let front = self.asserted(elem, &read, list.span.line);
        let test = self.tested(name, read, front, unchecked, test)?;
        let over_positions = format!("{word} {at}: int :: 0 <= {at} < |{xs}| {joint} {test}");
        Ok(match quantifier {
            Quantifier::All => format!("({binding}{over_positions})"),
            Quantifier::Any => {
                format!(
                    "({binding}({over_positions}) || ({}))",
                    over_elements(self)?
                )
            }
        })
    }

    /// Translates `value is pattern` to the tag tests a match row with that pattern gets. A
    /// pattern inside a pattern adds the test of a payload, after the test of its tag. The
    /// value is bound first when more than one test reads it.
    fn shape_test(&mut self, value: &Expr, pattern: &Pattern) -> Result<String, Limit> {
        let subject = self.ex(value)?;
        // The checker left no name in the pattern, so it gives tests and no bindings.
        let (mut tests, mut lets) = (Vec::new(), Vec::new());
        self.pattern(pattern, &subject, &mut tests, &mut lets)?;
        if let [only] = tests.as_slice() {
            return Ok(only.clone());
        }
        if tests.is_empty() {
            let message = "a pattern after is has no constructor";
            return Err(untranslated(pattern.span, message));
        }
        let held = self.fresh("t");
        tests.clear();
        self.pattern(pattern, &held, &mut tests, &mut lets)?;
        Ok(format!("(var {held} := {subject}; {})", tests.join(" && ")))
    }

    /// Translates `min(a, b)` or `max(a, b)` to a choice between the two arguments, decided by
    /// the comparison `test`. The text of each argument stands twice. An argument that itself
    /// holds a `min` or a `max` is bound to a variable first, since its text would otherwise
    /// double with every level of nesting.
    fn extremum(&mut self, a: &Expr, b: &Expr, test: &str) -> Result<String, Limit> {
        let mut lets = String::new();
        let mut part = |this: &mut Self, arg: &Expr| -> Result<String, Limit> {
            let text = this.ex(arg)?;
            if !arg.walk().into_iter().any(is_extremum) {
                return Ok(text);
            }
            let held = this.fresh("m");
            lets += &format!("var {held} := {text}; ");
            Ok(held)
        };
        let (a, b) = (part(self, a)?, part(self, b)?);
        Ok(format!("({lets}if ({a} {test} {b}) then {a} else {b})"))
    }

    /// The refined type of the elements of a list, found through the slices taken of it.
    /// The checker gives a slice and a read the base type, so the type of the expression
    /// does not say it. Nothing when the elements carry no refinement.
    fn source_elem<'a>(&'a self, list: &'a Expr) -> Option<&'a Type> {
        let mut list = list;
        while let ExprKind::Slice { list: inner, .. } | ExprKind::Segment { list: inner, .. } =
            &list.kind
        {
            list = inner;
        }
        let elem = list.ty()?.declared_elem(&self.decls)?;
        self.needs(elem).then_some(elem)
    }

    /// The refined type a divisor has as an element of a list, when no assertion says yet
    /// that it satisfies it: a read by position outside the test of a binder or from a slice,
    /// and the name of a binder over a slice. The backend does not find the refinement of
    /// such an element on its own, and with it that the divisor is positive.
    fn unchecked_elem<'a>(&'a self, divisor: &'a Expr) -> Option<&'a Type> {
        match &divisor.kind {
            ExprKind::Index { list, .. } => {
                let checked = !self.bound.is_empty()
                    && list
                        .ty()?
                        .declared_elem(&self.decls)
                        .is_some_and(|elem| self.needs(elem));
                self.source_elem(list).filter(|_| !checked)
            }
            ExprKind::Name(name) => {
                let bound = self.bound.iter().rev().find(|bound| bound.name == *name)?;
                bound.unchecked.as_ref()
            }
            _ => None,
        }
    }

    /// Translates `left / right` or `left % right` to the backend's own operator, which rounds
    /// down for a positive divisor. A divisor that is a positive literal needs nothing more.
    /// Any other is bound and asserted positive first, after the checked assertion that it
    /// satisfies its type where it is an element no other assertion covers. That one is the
    /// obligation `element satisfies its type`, as in front of the test of a binder. The
    /// assertion that the divisor is positive is an obligation of the tool with no tag, so
    /// it is blamed like a read out of range in its place.
    fn divided(&mut self, op: BinaryOp, left: &str, divisor: &Expr, right: &str) -> String {
        if literal(divisor).is_some_and(is_positive) {
            return format!("({left} {op} {right})");
        }
        let held = self.fresh("d");
        let check = match self.unchecked_elem(divisor).cloned() {
            Some(ty) => self.valid(&ty, &held),
            None => None,
        };
        let valid = match check {
            Some(check) => {
                let label = "element satisfies its type";
                let tag = self.mark(label, divisor.span.line, Role::Divisor);
                format!("assert {{:error \"{ELEMENT}\"}} {check}; {tag} ")
            }
            None => String::new(),
        };
        format!(
            "(var {held} := {right}; {valid}assert {{:error \"{DIVISOR}\"}} {held} > 0; ({left} {op} {held}))"
        )
    }

    /// Translates an expression. The result is atomic or parenthesized.
    fn ex(&mut self, e: &Expr) -> Result<String, Limit> {
        Ok(match &e.kind {
            ExprKind::Int(value) => value.to_string(),
            ExprKind::Bool(flag) => flag.to_string(),
            ExprKind::Name(name) => {
                match self.bound.iter().rev().find(|bound| bound.name == *name) {
                    Some(bound) => bound.text.clone(),
                    None => format!("v_{name}"),
                }
            }
            ExprKind::List(items) if items.is_empty() => {
                let nil = self.fresh("nil");
                let ty = self.dty(e.ty().ok_or_else(|| untyped(e.span))?, e.span)?;
                format!("(var {nil}: {ty} := []; {nil})")
            }
            ExprKind::List(items) => format!("[{}]", joined(items, ", ", |x| self.ex(x))?),
            ExprKind::Record { name, fields } => {
                let Some(TypeDecl::Record(d)) = self.decls.get(&**name).copied() else {
                    let message = "record construction names no record type";
                    return Err(untranslated(e.span, message));
                };
                // The values in declaration order. A field given twice keeps its last value.
                let given = |wanted: &Name| fields.iter().rev().find(|(field, _)| field == wanted);
                let declared = |field: &Name| d.fields.iter().any(|f| f.name == *field);
                let values: Option<Vec<&Expr>> = d
                    .fields
                    .iter()
                    .map(|f| given(&f.name).map(|(_, value)| value))
                    .collect();
                let Some(values) =
                    values.filter(|_| fields.iter().all(|(field, _)| declared(field)))
                else {
                    let message = format!("record {} needs each field exactly once", d.name);
                    return Err(untranslated(e.span, message));
                };
                let args = joined(values, ", ", |x| self.ex(x))?;
                self.checked(format!("C_{}({args})", d.name), e)?
            }
            ExprKind::Variant { name, args } => {
                if !self.ctors.contains_key(&**name) {
                    return Err(untranslated(e.span, format!("unknown constructor {name}")));
                }
                let build = if args.is_empty() {
                    format!("C_{name}")
                } else {
                    format!("C_{name}({})", joined(args, ", ", |x| self.ex(x))?)
                };
                self.checked(build, e)?
            }
            ExprKind::With { base, field, value } => {
                let build = format!("{}.(d_{field} := {})", self.ex(base)?, self.ex(value)?);
                self.checked(build, e)?
            }
            ExprKind::Field { base, field } => format!("{}.d_{field}", self.ex(base)?),
            ExprKind::Index { list, index } => {
                let read = format!("{}[{}]", self.ex(list)?, self.ex(index)?);
                if self.bound.is_empty() {
                    read
                } else {
                    let declared = list.ty().ok_or_else(|| untyped(list.span))?;
                    match declared.declared_elem(&self.decls) {
                        Some(elem) => self.element(read, elem, e.span.line),
                        None => read,
                    }
                }
            }
            ExprKind::Slice { list, start } => {
                format!("{}[{}..]", self.ex(list)?, self.ex(start)?)
            }
            ExprKind::Segment { list, start, end } => {
                let list = self.ex(list)?;
                let start = match start {
                    Some(start) => self.ex(start)?,
                    None => String::new(),
                };
                format!("{list}[{start}..{}]", self.ex(end)?)
            }
            ExprKind::InRange {
                item,
                low,
                high,
                negated,
            } => {
                let item = self.ex(item)?;
                let inside = format!("({} <= {item} < {})", self.ex(low)?, self.ex(high)?);
                if *negated {
                    format!("(!{inside})")
                } else {
                    inside
                }
            }
            ExprKind::Quantified {
                quantifier,
                name,
                domain,
                test,
                ..
            } => self.quantified(*quantifier, name, domain, test)?,
            ExprKind::Is {
                value,
                pattern,
                negated,
            } => {
                let test = self.shape_test(value, pattern)?;
                if *negated { format!("(!{test})") } else { test }
            }
            // No function has the name `min` or `max`, so the built-in ones come first.
            ExprKind::Call { name, args } => match (&**name, args.as_slice()) {
                ("min", [a, b]) => self.extremum(a, b, "<=")?,
                ("max", [a, b]) => self.extremum(a, b, ">=")?,
                _ => {
                    let translated = joined(args, ", ", |x| self.ex(x))?;
                    if self.funcs.contains(&**name) {
                        format!("f_{name}({translated})")
                    } else {
                        match (&**name, args.len()) {
                            ("len", 1) => format!("|{translated}|"),
                            ("ordered" | "multiset", 1) => format!("{name}({translated})"),
                            _ => {
                                let message = format!("call to unknown function {name}");
                                return Err(untranslated(e.span, message));
                            }
                        }
                    }
                }
            },
            ExprKind::Unary { op, operand } => {
                let sign = match op {
                    UnaryOp::Not => "!",
                    UnaryOp::Neg => "-",
                };
                format!("({sign}{})", self.ex(operand)?)
            }
            ExprKind::Binary {
                op,
                left,
                right: second,
            } => {
                let (left, right) = (self.ex(left)?, self.ex(second)?);
                match op {
                    BinaryOp::And => format!("({left} && {right})"),
                    BinaryOp::Or => format!("({left} || {right})"),
                    BinaryOp::Implies => format!("({left} ==> {right})"),
                    BinaryOp::NotIn => format!("({left} !in {right})"),
                    BinaryOp::Div | BinaryOp::Mod => self.divided(*op, &left, second, &right),
                    BinaryOp::Add
                    | BinaryOp::Sub
                    | BinaryOp::Mul
                    | BinaryOp::Eq
                    | BinaryOp::Ne
                    | BinaryOp::Lt
                    | BinaryOp::Le
                    | BinaryOp::Gt
                    | BinaryOp::Ge
                    | BinaryOp::In => format!("({left} {op} {right})"),
                }
            }
        })
    }
}

// ---- Proof hints ----

/// A generated function as found in the generated text.
struct Head<'a> {
    /// The index of its header line.
    at: usize,
    function: &'a Function,
    /// The header from the generated name on.
    signature: &'a str,
}

/// The owning source function, the generated name and the signature of a generated function
/// header line.
fn header(line: &str) -> Option<(&str, &str, &str)> {
    let rest = line.strip_prefix("/*@")?;
    let owner = &rest[..run_length(rest, is_word)];
    let rest = rest[owner.len()..].strip_prefix("*/ ")?;
    if owner.is_empty() {
        return None;
    }
    rest.rmatch_indices("ghost function ")
        .find_map(|(at, keyword)| {
            let signature = &rest[at + keyword.len()..];
            let name = hints::generated_name(signature)?;
            signature[name.len()..]
                .starts_with('(')
                .then_some((owner, name, signature))
        })
}

/// True for a clause line that gives a function its measure.
fn is_measure(line: &str) -> bool {
    let rest = line.trim_start_matches(text::is_space);
    let Some(digits) = rest.strip_prefix("/*#").filter(|_| rest.len() < line.len()) else {
        return false;
    };
    let len = run_length(digits, is_digit);
    len > 0 && digits[len..].starts_with("*/ decreases ")
}

/// Adds the hints of every companion whose targets all exist, then appends its declarations.
/// Clauses go before the body, lemma calls go before the selection of the function's own
/// body. Every added line carries its own tag, and every generated line is kept verbatim and
/// in order. The places of the rows follow their lines.
fn attach(generator: &mut Gen, text: &str, companions: &[Companion]) -> Result<String, HintError> {
    let changed = || HintError::new("generated lines changed while attaching hints".to_string());
    let lines = text::split_lines(text);
    // Looked up once per header line, so the lookup must not walk the functions.
    let mut functions: HashMap<&str, &Function> = HashMap::new();
    for function in &generator.program.functions {
        functions.entry(&function.name).or_insert(function);
    }
    let mut heads = HashMap::new();
    for (at, line) in lines.iter().enumerate() {
        if let Some((owner, name, signature)) = header(line)
            && let Some(&function) = functions.get(owner)
        {
            let head = Head {
                at,
                function,
                signature,
            };
            heads.insert(name, head);
        }
    }
    let mut before: HashMap<usize, Vec<String>> = HashMap::new();
    let mut tail = Vec::new();
    let mut measured = HashSet::new();
    for c in companions {
        let found = |target: &String| heads.get(target.as_str());
        let Some(first) = c.targets.first().and_then(|(target, _)| found(target)) else {
            continue;
        };
        if !c.targets.iter().all(|(target, _)| found(target).is_some()) {
            continue;
        }
        for (target, signature) in &c.targets {
            let now = found(target).map_or("", |head| head.signature);
            if now != signature {
                let message = format!("{} is stale, {target} is now {now}", c.name);
                return Err(HintError::about(target, message));
            }
        }
        for (k, insert) in c.inserts.iter().enumerate() {
            let target = &insert.target;
            let Some(head) = found(target) else {
                let message = format!(
                    "{}: {} hint for {target} names no function directive",
                    c.name, insert.kind
                );
                return Err(HintError::about(target, message));
            };
            let opening = lines[head.at..].iter().position(|line| *line == "{");
            let start = head.at + opening.ok_or_else(changed)?;
            let owner = &head.function.name;
            generator.owner = owner.clone();
            let used = generator.hinted.entry(owner.clone()).or_default();
            if !used.contains(&c.name) {
                used.push(c.name.clone());
            }
            let label = format!("{} hint {} from {}", insert.kind, k + 1, c.name);
            let line = head.function.span.line;
            match insert.kind {
                hints::Kind::Ensures => {
                    let tag = generator.mark(label, line, Role::Ensures);
                    let added = format!("  {tag} ensures {}", insert.text);
                    before.entry(start).or_default().push(added);
                }
                hints::Kind::Decreases => {
                    let clauses = lines.get(head.at + 1..start).unwrap_or_default();
                    if clauses.iter().any(|line| is_measure(line)) || !measured.insert(target) {
                        let message = format!("{} gives {target} a second measure", c.name);
                        return Err(HintError::about(target, message));
                    }
                    let tag = generator.mark(label, line, Role::Assert);
                    let added = format!("  {tag} decreases {}", insert.text);
                    before.entry(start).or_default().push(added);
                    let given = Measure::Companion(c.name.clone());
                    generator.measures.insert(owner.clone(), given);
                }
                hints::Kind::Call => {
                    // The lines of the function's own body stand at this indentation. Those
                    // of a body under a row stand deeper, inside the selection, so the call
                    // goes in front of the selection and never into a branch.
                    let bound =
                        |line: &&str| line.starts_with("  var ") || line.starts_with("  assert ");
                    let rest = lines.get(start + 1..).unwrap_or_default();
                    let selection = rest.iter().position(|line| !bound(line));
                    let pick = start + 1 + selection.ok_or_else(changed)?;
                    let tag = generator.mark(label, line, Role::Assert);
                    let added = format!("  {}; {tag}", insert.text);
                    before.entry(pick).or_default().push(added);
                }
            }
        }
        generator.owner = Name::from(c.name.as_str());
        // What a companion declares has the measure the companion states or leaves out.
        let own = Measure::Companion(c.name.clone());
        generator.measures.insert(generator.owner.clone(), own);
        let tag = generator.mark(
            "companion declarations verify",
            first.function.span.line,
            Role::Body,
        );
        tail.push(format!(
            "// Checked proof hints from {0}. /*@{0}*/ {tag}",
            c.name
        ));
        tail.extend(text::split_lines(&c.text).into_iter().map(str::to_string));
    }
    let mut out = Vec::with_capacity(lines.len() + tail.len());
    for (n, line) in lines.iter().enumerate() {
        out.extend(before.get(&n).into_iter().flatten().map(String::as_str));
        out.push(line);
    }
    out.extend(tail.iter().map(String::as_str));
    let mut rest = out.iter();
    if !lines.iter().all(|line| rest.any(|kept| kept == line)) {
        return Err(changed());
    }
    // Every row moves down by the lines added in front of it. None is added inside a result.
    for place in generator.places.iter_mut().chain(&mut generator.clauses) {
        let ahead = before.iter().filter(|(at, _)| **at < place.first);
        let by = ahead.map(|(_, added)| added.len()).sum();
        *place = place.moved(by);
    }
    Ok(out.join("\n") + "\n")
}

/// The one source text that `emit` prints and `verify` checks. An untranslatable construct
/// or a rejected companion is a limit, and the generator then names what it was working on.
fn source(generator: &mut Gen, companions: &[Source]) -> Result<String, Limit> {
    let text = generator.render()?;
    let linted = companions
        .iter()
        .map(|(name, text)| hints::parse(name, text))
        .collect::<Result<Vec<_>, _>>();
    let attached = linted.and_then(|found| attach(generator, &text, &found));
    attached.map_err(|rejected| {
        let target = rejected.target.as_deref().unwrap_or("");
        let owner = target.strip_prefix("f_").unwrap_or(target);
        let functions = &generator.program.functions;
        let span = functions
            .iter()
            .find(|f| *f.name == *owner)
            .map_or(Span::START, |f| f.span);
        generator.owner = Name::from(if owner.is_empty() {
            "proof hints"
        } else {
            owner
        });
        Limit {
            stage: Stage::Proof,
            span,
            message: format!("proof hint rejected: {rejected}"),
        }
    })
}

// ---- Backend ----

/// Absolute form of a path, with `.` and `..` resolved by name and not through the file
/// system.
fn absolute(path: &Path) -> PathBuf {
    let mut out = if path.is_absolute() {
        PathBuf::new()
    } else {
        env::current_dir().unwrap_or_default()
    };
    for part in path.components() {
        match part {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            Component::Prefix(_) | Component::RootDir | Component::Normal(_) => out.push(part),
        }
    }
    out
}

fn has_directory(path: &Path) -> bool {
    path.as_os_str().as_bytes().contains(&b'/')
}

/// True for something that is not a directory and has an execute permission. Whether that
/// permission is the caller's shows when the file is started.
fn is_executable(path: &Path) -> bool {
    fs::metadata(path).is_ok_and(|found| !found.is_dir() && found.permissions().mode() & 0o111 != 0)
}

/// Finds a command the way a shell would: a name with a directory part is taken as given, a
/// bare name is tried in every directory of the search path, in order.
fn which(command: &Path, search: Option<&OsStr>) -> Option<PathBuf> {
    if has_directory(command) {
        return is_executable(command).then(|| command.to_path_buf());
    }
    let search = search.unwrap_or(OsStr::new(DEFAULT_SEARCH));
    if search.is_empty() {
        return None;
    }
    env::split_paths(search)
        .map(|directory| directory.join(command))
        .find(|candidate| is_executable(candidate))
}

/// The backend to run: the one the BACKEND variable names, else the local one, else the
/// installed one. A named backend that is not found is still returned, and starting it
/// reports why it cannot be used.
fn backend() -> Option<PathBuf> {
    let search = env::var_os("PATH");
    if let Some(given) = env::var_os("BACKEND").filter(|given| !given.is_empty()) {
        let given = PathBuf::from(given);
        let found = which(&given, search.as_deref());
        return Some(found.map_or(given, |found| absolute(&found)));
    }
    let local = Path::new(LOCAL_BACKEND);
    if local.is_file() {
        return Some(local.to_path_buf());
    }
    which(Path::new(INSTALLED_BACKEND), search.as_deref())
}

/// The system's reason for an error, without the error number the standard library appends.
fn reason(error: &io::Error) -> String {
    let shown = error.to_string();
    let end = error
        .raw_os_error()
        .and_then(|_| shown.rfind(" (os error "));
    shown[..end.unwrap_or(shown.len())].to_string()
}

/// A failure of the system under the backend: the error number, the system's reason and the
/// path, in the recorded wording.
fn unavailable(error: &io::Error, path: Option<&Path>) -> Unavailable {
    let code = error
        .raw_os_error()
        .map_or(String::new(), |code| format!("[Errno {code}] "));
    let path = path.map_or(String::new(), |path| {
        format!(": {}", text::quoted(&path.to_string_lossy()))
    });
    Unavailable(format!("{code}{}{path}", reason(error)))
}

/// A private directory for one backend run, removed with everything in it when the value
/// goes away.
struct Scratch(PathBuf);

impl Scratch {
    /// Creates the directory under the first usable temporary location, readable by the
    /// owner only.
    fn new() -> Result<Scratch, Unavailable> {
        let mut parents: Vec<PathBuf> = ["TMPDIR", "TEMP", "TMP"]
            .iter()
            .filter_map(env::var_os)
            .filter(|value| !value.is_empty())
            .map(PathBuf::from)
            .collect();
        parents.extend(["/tmp", "/var/tmp", "/usr/tmp"].map(PathBuf::from));
        parents.extend(env::current_dir());
        for parent in &parents {
            let parent = absolute(parent);
            for _ in 0..NAME_ATTEMPTS {
                let path = parent.join(format!("tmp{}", random_name()));
                match fs::DirBuilder::new().mode(0o700).create(&path) {
                    Ok(()) => return Ok(Scratch(path)),
                    Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
                    Err(_) => break,
                }
            }
        }
        let tried: Vec<String> = parents
            .iter()
            .map(|parent| text::quoted(&parent.to_string_lossy()))
            .collect();
        Err(Unavailable(format!(
            "[Errno 2] No usable temporary directory found in [{}]",
            tried.join(", ")
        )))
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        drop(fs::remove_dir_all(&self.0));
    }
}

/// Eight characters nobody can predict, for the name of a private directory.
fn random_name() -> String {
    const ALPHABET: &[u8] = b"abcdefghijklmnopqrstuvwxyz0123456789_";
    // Every new hasher state is keyed with fresh random bits.
    let mut bits = RandomState::new().build_hasher().finish();
    let mut name = String::new();
    for _ in 0..8 {
        let (rest, at) = (bits / 37, (bits % 37) as usize);
        name.push(char::from(ALPHABET[at]));
        bits = rest;
    }
    name
}

/// A started backend. It is stopped and collected when the value goes away, so no way out of
/// a run leaves a process behind.
struct Running(Child);

impl Drop for Running {
    fn drop(&mut self) {
        // Stopping a process that already ended does nothing.
        drop(self.0.kill());
        drop(self.0.wait());
    }
}

/// Reads a pipe to its end on a thread of its own and sends what it held.
fn drain(
    mut pipe: impl Read + Send + 'static,
    slot: usize,
    to: Sender<(usize, io::Result<Vec<u8>>)>,
) -> io::Result<()> {
    let read = move || {
        let mut bytes = Vec::new();
        let outcome = pipe.read_to_end(&mut bytes).map(|_| bytes);
        // Nobody listens after a timeout.
        drop(to.send((slot, outcome)));
    };
    thread::Builder::new().spawn(read).map(drop)
}

/// Waits for a started backend until the deadline. Returns its exit code and everything it
/// printed, standard output first, or nothing when it ran out of time. A backend ended by a
/// signal has the negated signal number as its code.
///
/// The wait blocks on the output of the backend, which ends when the backend does. Only
/// between that end and the exit does it look at the process in growing pauses.
fn finish(mut backend: Running, deadline: Instant) -> Result<Option<(i32, String)>, Unavailable> {
    let lost = |error: io::Error| unavailable(&error, None);
    let (Some(stdout), Some(stderr)) = (backend.0.stdout.take(), backend.0.stderr.take()) else {
        let message = "the output of the backend is not captured";
        return Err(Unavailable(message.to_string()));
    };
    let (send, receive) = mpsc::channel();
    drain(stdout, 0, send.clone()).map_err(lost)?;
    drain(stderr, 1, send).map_err(lost)?;
    let left = || deadline.saturating_duration_since(Instant::now());
    let mut streams = [None, None];
    while streams.iter().any(Option::is_none) {
        match receive.recv_timeout(left()) {
            Ok((slot, bytes)) => streams[slot] = Some(bytes.map_err(lost)?),
            Err(RecvTimeoutError::Timeout) => return Ok(None),
            Err(RecvTimeoutError::Disconnected) => {
                let message = "the output of the backend could not be read";
                return Err(Unavailable(message.to_string()));
            }
        }
    }
    let mut pause = Duration::from_millis(1);
    let status = loop {
        if let Some(status) = backend.0.try_wait().map_err(lost)? {
            break status;
        }
        if left().is_zero() {
            return Ok(None);
        }
        thread::sleep(pause.min(left()));
        pause = (pause * 2).min(LONGEST_PAUSE);
    };
    // Output is read as text: bytes that are no text are replaced, and every line ending
    // becomes a line feed.
    let output: String = streams
        .iter()
        .flatten()
        .map(|bytes| {
            String::from_utf8_lossy(bytes)
                .replace("\r\n", "\n")
                .replace('\r', "\n")
        })
        .collect();
    let code = status.code().or(status.signal().map(|signal| -signal));
    Ok(Some((code.unwrap_or(-1), output)))
}

/// A number written in decimal digits of any script. A number too large to hold is the
/// largest one, which no line and no tag has.
fn number(digits: &str) -> usize {
    digits
        .chars()
        .filter_map(text::decimal_digit)
        .fold(0_usize, |value, digit| {
            value.saturating_mul(10).saturating_add(usize::from(digit))
        })
}

/// Reads `(line,column): Error: message` or `(line,column): Related location: message`,
/// wherever it starts in the line. Returns the line number, whether it is an error, and the
/// message.
fn diagnostic(line: &str) -> Option<(usize, bool, &str)> {
    line.match_indices('(').find_map(|(at, _)| {
        let rest = &line[at + 1..];
        let (digits, rest) = rest.split_at(run_length(rest, is_digit));
        let rest = rest.strip_prefix(',')?;
        let columns = run_length(rest, is_digit);
        let rest = rest[columns..].strip_prefix("): ")?;
        if digits.is_empty() || columns == 0 {
            return None;
        }
        if let Some(message) = rest.strip_prefix("Error: ") {
            Some((number(digits), true, message))
        } else {
            let message = rest.strip_prefix("Related location: ")?;
            Some((number(digits), false, message))
        }
    })
}

/// The errors in the output of the backend, each with the lines of the related locations
/// that follow it.
fn errors(output: &str) -> Vec<BackendError> {
    let mut found: Vec<BackendError> = Vec::new();
    for (line, is_error, message) in output.split('\n').filter_map(diagnostic) {
        if is_error {
            found.push(BackendError {
                line,
                message: message.trim_matches(text::is_space).to_string(),
                related: Vec::new(),
            });
        } else if let Some(last) = found.last_mut() {
            last.related.push(line);
        }
    }
    found
}

/// True for the summary line of a run that verified something and failed nothing.
fn all_verified(summary: &str) -> bool {
    summary
        .strip_prefix("Dafny program verifier finished with ")
        .and_then(|rest| rest.strip_suffix(" verified, 0 errors"))
        .is_some_and(|count| {
            count.starts_with(|c: char| matches!(c, '1'..='9')) && count.chars().all(is_digit)
        })
}

/// What the backend prints for a quantifier it finds no term to instantiate with.
const NO_TRIGGER: &str = "Warning: Could not find a trigger for this quantifier";
/// How the backend starts the message of a failure inside itself. What follows is its own
/// internal text, which the report leaves out.
const INTERNAL: &str = "Internal error";
/// What the backend says about a result that breaks a guarantee. It gives the line of the
/// result, so the report names the row instead (see `worded`).
const RETURN_PATH: &str = "a postcondition could not be proved on this return path";

/// How a run of the backend ended.
#[derive(Debug, PartialEq, Eq)]
enum Ending {
    /// Everything verified. Nothing else is taken as proof.
    Verified,
    /// The backend gave no report: it is missing, could not be started or ran out of time.
    /// The text says which.
    Silent(String),
    /// The backend failed inside itself or was ended by a signal, so its report is not whole.
    Internal,
    /// The backend found no term for a quantifier, which `unusable` did not foresee.
    Untriggered,
    /// The backend ran to its end and not everything verified.
    Failed,
}

/// Verifies the text in a private directory and returns the errors the backend reported
/// with how the run ended. Only exit code zero, no error and the summary of a full success
/// count as verified.
fn run(
    binary: &Path,
    text: &str,
    timeout: Duration,
) -> Result<(Vec<BackendError>, Ending), Unavailable> {
    let scratch = Scratch::new()?;
    let directory = &scratch.0;
    let source = directory.join(SOURCE_NAME);
    fs::write(&source, text).map_err(|e| unavailable(&e, Some(&source)))?;
    // A path with a directory part is looked up from the working directory of the backend, a
    // bare name on the search path.
    let program = if has_directory(binary) {
        directory.join(binary)
    } else {
        binary.to_path_buf()
    };
    let started = Command::new(program)
        .arg("verify")
        .arg(&source)
        .args(["--verification-time-limit", &SECONDS.to_string()])
        .args(["--cores", "1"])
        .current_dir(directory)
        .stdin(Stdio::inherit())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn();
    let child = match started {
        Ok(child) => Running(child),
        Err(e) => {
            let note = format!("the backend could not be started: {}", reason(&e));
            return Ok((Vec::new(), Ending::Silent(note)));
        }
    };
    let Some((code, output)) = finish(child, Instant::now() + timeout)? else {
        let seconds = timeout.as_secs();
        let note = format!("the backend ran out of time after {seconds} seconds");
        return Ok((Vec::new(), Ending::Silent(note)));
    };
    let output = output.replace(&*directory.to_string_lossy(), "");
    let errors = errors(&output);
    let summary = text::split_lines(&output)
        .into_iter()
        .rev()
        .map(|line| line.trim_matches(text::is_space))
        .find(|line| !line.is_empty())
        .unwrap_or("");
    if code == 0 && errors.is_empty() && all_verified(summary) {
        return Ok((errors, Ending::Verified));
    }
    // A negative code is the number of the signal that ended the backend.
    let internal = code < 0 || errors.iter().any(|e| e.message.starts_with(INTERNAL));
    let ending = if internal {
        Ending::Internal
    } else if output.contains(NO_TRIGGER) {
        Ending::Untriggered
    } else {
        Ending::Failed
    };
    Ok((errors, ending))
}

// ---- Evidence ----

/// Where the tags and the owners sit in the checked text.
#[derive(Debug, Default)]
struct Layout<'t> {
    /// Tag numbers per line, lines counted from 1.
    ids: HashMap<usize, Vec<usize>>,
    /// The first line of every function, type predicate and companion, in order.
    starts: Vec<usize>,
    /// The name each of those lines gives.
    owners: Vec<&'t str>,
}

/// The numbers of all tags on a line.
fn tag_ids(line: &str) -> Vec<usize> {
    let mut found = Vec::new();
    let mut rest = line;
    while let Some(at) = rest.find("/*#") {
        let digits = &rest[at + 3..];
        let len = run_length(digits, is_digit);
        if len > 0 && digits[len..].starts_with("*/") {
            found.push(number(&digits[..len]));
            rest = &digits[len + 2..];
        } else {
            rest = &rest[at + 1..];
        }
    }
    found
}

/// The name in the first owner marker of a line.
fn home(line: &str) -> Option<&str> {
    line.match_indices("/*@").find_map(|(at, marker)| {
        let rest = &line[at + marker.len()..];
        let len = run_length(rest, |c| is_word(c) || c == '.');
        (len > 0 && rest[len..].starts_with("*/")).then(|| &rest[..len])
    })
}

impl Layout<'_> {
    /// The name of the function, type predicate or companion whose text holds the line.
    fn owner(&self, line: usize) -> &str {
        let before = self.starts.partition_point(|start| *start <= line);
        let at = before.checked_sub(1);
        at.and_then(|at| self.owners.get(at).copied())
            .unwrap_or("<program>")
    }
}

fn layout(text: &str) -> Layout<'_> {
    let mut found = Layout::default();
    for (index, line) in text::split_lines(text).into_iter().enumerate() {
        let ids = tag_ids(line);
        if !ids.is_empty() {
            found.ids.insert(index + 1, ids);
        }
        if let Some(owner) = home(line) {
            found.starts.push(index + 1);
            found.owners.push(owner);
        }
    }
    found
}

/// True for what the backend says when it cannot show that a function ends. Each of its
/// messages about that names the clause the generated text states a measure with.
fn is_termination(message: &str) -> bool {
    message.contains("decreases")
}

/// Picks the obligation a backend error belongs to: a postcondition it names, else an
/// obligation on its own line, else a related postcondition, else the termination or the
/// body of the function around it. The assertion that a divisor satisfies the type of its
/// list takes its own failure and no other error of its line.
fn blame(tags: &[Tag], layout: &Layout, error: &BackendError) -> usize {
    let on = |line: &usize, wanted: &[Role]| {
        let ids = layout.ids.get(line).into_iter().flatten();
        ids.copied()
            .find(|i| tags.get(*i).is_some_and(|tag| wanted.contains(&tag.role)))
    };
    let related = || {
        error
            .related
            .iter()
            .find_map(|line| on(line, &[Role::Ensures]))
    };
    let named = error
        .message
        .contains("postcondition")
        .then(related)
        .flatten();
    let own = || {
        if error.message == ELEMENT {
            on(&error.line, &[Role::Divisor])
        } else {
            on(&error.line, &[Role::Assert, Role::Requires, Role::Ensures])
        }
    };
    if let Some(found) = named.or_else(own).or_else(related) {
        return found;
    }
    let owner = layout.owner(error.line);
    let first = if is_termination(&error.message) {
        Role::Termination
    } else {
        Role::Body
    };
    let of_owner = |wanted| {
        tags.iter()
            .position(|tag| *tag.function == *owner && tag.role == wanted)
    };
    of_owner(first)
        .or_else(|| of_owner(Role::Body))
        .unwrap_or(0)
}

/// The reason the report gives for a backend error. Three kinds are said in the terms of the
/// source and every other keeps the wording of the backend:
/// - A failure inside the backend gives none of its text.
/// - A function that is not shown to end names the measure that was tried: the one the
///   translation proposed, in the contract language, or the companion that gave it.
/// - A result that breaks a guarantee names its row, the innermost one when bodies stand
///   under rows. For a stated fact the backend names no result. The clause it could not
///   prove is its first related line, and the clause of a row in the lemma names the row.
///   The wording of the backend stays otherwise, as in the declarations of a companion.
fn worded(generator: &Gen, layout: &Layout, error: &BackendError) -> String {
    let message = &error.message;
    if message.starts_with(INTERNAL) {
        return FAILED_INTERNALLY.to_string();
    }
    if is_termination(message) {
        return match generator.measures.get(layout.owner(error.line)) {
            Some(Measure::Proposed(measure)) => {
                format!("termination is not shown. The measure tried is {measure}")
            }
            Some(Measure::Companion(companion)) => {
                format!("termination is not shown with the measure of {companion}")
            }
            None => "termination is not shown. No measure was found".to_string(),
        };
    }
    if message == RETURN_PATH {
        // A row under a row starts after the row around it, so the innermost starts last.
        let holds = |place: &&Place| (place.first..=place.last).contains(&error.line);
        let around = generator.places.iter().filter(holds);
        let result = around.max_by_key(|place| place.first);
        let clause = || {
            let related = error.related.first()?;
            generator.clauses.iter().find(|row| row.first == *related)
        };
        if let Some(Place { row, line, .. }) = result.or_else(clause) {
            return format!("a postcondition could not be proved for row {row} (line {line})");
        }
    }
    message.clone()
}

/// The reason on every line when the backend failed inside itself.
const FAILED_INTERNALLY: &str = "the backend failed internally";
/// How many failed obligations a line without a cause names.
const NAMED: usize = 3;

/// The reason on a line the backend blamed nothing on, or nothing when everything verified.
/// After a run that reported, it names the obligations in `blamed`, the ones the backend
/// did fail: in source order, the first three by name and the others by their number. It
/// claims nothing about the obligation of its own line, since a failure can hide others.
fn note(ending: &Ending, tags: &[Tag], blamed: &[usize]) -> Option<String> {
    let unproved = "the program is not proved";
    Some(match ending {
        Ending::Verified => return None,
        Ending::Silent(why) => why.clone(),
        Ending::Internal => FAILED_INTERNALLY.to_string(),
        Ending::Untriggered => {
            format!("{unproved}. The backend cannot use the test of an all or any in this program.")
        }
        Ending::Failed => {
            let mut failed: Vec<(usize, &Tag)> = blamed
                .iter()
                .filter_map(|id| tags.get(*id).map(|tag| (*id, tag)))
                .collect();
            if failed.is_empty() {
                return Some(format!("{unproved}. The backend named no obligation"));
            }
            // Obligations of one line keep the order the report lists them in.
            failed.sort_by_key(|(id, tag)| (tag.line, *id));
            let named: Vec<String> = failed
                .iter()
                .take(NAMED)
                .map(|(_, tag)| format!("{} {} (line {})", tag.function, tag.obligation, tag.line))
                .collect();
            let more = match failed.len().saturating_sub(NAMED) {
                0 => String::new(),
                more => format!(" and {more} more"),
            };
            format!("{unproved}. Failed: {}{more}", named.join(", "))
        }
    })
}

/// One piece of evidence per tag. Everything is proved only after a run that verified.
/// After any other, nothing is, and an obligation the backend blamed carries the reasons
/// for its errors instead of the note.
fn evidence(
    generator: &Gen,
    text: &str,
    ending: &Ending,
    errors: &[BackendError],
) -> Vec<Evidence> {
    let layout = layout(text);
    let tags = &generator.tags;
    let mut reasons: HashMap<usize, Vec<String>> = HashMap::new();
    for error in errors {
        let mut message = worded(generator, &layout, error);
        if message.contains("precondition") {
            let lines = error.related.iter();
            let ids = lines.flat_map(|line| layout.ids.get(line).into_iter().flatten());
            for callee in ids.filter_map(|id| tags.get(*id)) {
                if callee.role == Role::Requires {
                    let Tag {
                        function,
                        obligation,
                        line,
                        ..
                    } = callee;
                    message += &format!(" (see {function} {obligation}, source line {line})");
                }
            }
        }
        let blamed = reasons.entry(blame(tags, &layout, error)).or_default();
        if !blamed.contains(&message) {
            blamed.push(message);
        }
    }
    let blamed: Vec<usize> = reasons.keys().copied().collect();
    let note = note(ending, tags, &blamed);
    let item = |(i, tag): (usize, &Tag)| {
        let suffix = match generator.hinted.get(&tag.function) {
            Some(used) if !used.is_empty() => {
                format!(" (checked proof hints from {})", used.join(", "))
            }
            _ => String::new(),
        };
        let (status, detail) = match &note {
            None => (
                ProofStatus::Proved,
                "verified for admitted inputs".to_string(),
            ),
            Some(note) => {
                let blamed = reasons
                    .get(&i)
                    .map_or(String::new(), |found| found.join("; "));
                let detail = if blamed.is_empty() {
                    note.clone()
                } else {
                    blamed
                };
                (ProofStatus::Unresolved, detail)
            }
        };
        Evidence {
            function: tag.function.to_string(),
            obligation: tag.obligation.clone(),
            line: tag.line,
            status,
            detail: detail + &suffix,
        }
    };
    tags.iter().enumerate().map(item).collect()
}

// ---- Public interface ----

/// Self-contained proof source for a checked program, with applicable proof hints. This is
/// the exact text `verify` checks. A construct without a translation or a rejected
/// companion is a limit.
pub fn emit(program: &Program) -> Result<String, Limit> {
    emit_with(program, &COMPANIONS)
}

/// `emit` with the given companions.
fn emit_with(program: &Program, companions: &[Source]) -> Result<String, Limit> {
    source(&mut Gen::new(program), companions)
}

/// The obligations of a checked program. Proved ones appear only when the whole generated
/// source verifies. A missing backend, an untranslatable construct or a rejected companion
/// leaves everything unresolved. A range test the backend cannot use is reported alone, and
/// the backend is not run. The only error is a failure of the system under the backend.
pub fn verify(program: &Program) -> Result<Vec<Evidence>, Unavailable> {
    verify_with(program, &COMPANIONS, backend().as_deref(), TIMEOUT)
}

/// A warning when the backend is not the version this tool was tested with, or does not say
/// which it is. Nothing when none is found or it cannot be started, since `verify` reports that.
pub fn version_warning() -> Option<String> {
    version_warning_of(&backend()?, VERSION_TIMEOUT)
}

fn version_warning_of(binary: &Path, timeout: Duration) -> Option<String> {
    let started = Command::new(binary)
        .arg("--version")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn();
    let answer = finish(Running(started.ok()?), Instant::now() + timeout);
    let said = match &answer {
        Ok(Some((0, output))) => output.lines().next().unwrap_or("").trim(),
        _ => "",
    };
    // A build may follow the version after a plus sign.
    if said.split('+').next() == Some(TESTED_VERSION) {
        return None;
    }
    let found = if said.is_empty() {
        "does not name its version".to_string()
    } else {
        let start: String = said.chars().take(40).collect();
        format!("answers --version with {}", text::quoted(&start))
    };
    Some(format!(
        "warning: the backend {found}. This tool was tested with {TESTED_VERSION}, and another version can prove more, less or wrongly."
    ))
}

/// `verify` with the given companions, the given backend and the given
/// time for its run.
fn verify_with(
    program: &Program,
    companions: &[Source],
    backend: Option<&Path>,
    timeout: Duration,
) -> Result<Vec<Evidence>, Unavailable> {
    let unusable = unusable(program);
    if !unusable.is_empty() {
        return Ok(unusable);
    }
    let mut generator = Gen::new(program);
    let text = match source(&mut generator, companions) {
        Ok(text) => text,
        Err(stopped) => {
            let obligation = match stopped.stage {
                Stage::Proof => "proof hints",
                Stage::Translation | Stage::Execution => "translation",
            };
            return Ok(vec![Evidence {
                function: generator.owner.to_string(),
                obligation: obligation.to_string(),
                line: stopped.span.line,
                status: ProofStatus::Unresolved,
                detail: stopped.message,
            }]);
        }
    };
    let Some(binary) = backend else {
        let note = "no verification backend found, set the BACKEND variable";
        let ending = Ending::Silent(note.to_string());
        return Ok(evidence(&generator, &text, &ending, &[]));
    };
    let (errors, ending) = run(binary, &text, timeout)?;
    Ok(evidence(&generator, &text, &ending, &errors))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{checker, parser};

    /// Without hints, the guarantee of main needs induction over total, and up needs a measure.
    const SOURCE: &str = "\
fn nonneg(xs: List<Int>) -> Bool
  when len(xs) == 0 => true
  when len(xs) > 0 => xs[0] >= 0 and nonneg(xs[1:])

fn total(xs: List<Int>) -> Int
  when len(xs) == 0 => 0
  when len(xs) > 0 => xs[0] + total(xs[1:])

fn up(i: Int, n: Int) -> Int
  requires i <= n
  ensures result == n - i
  when i == n => 0
  when i < n => 1 + up(i + 1, n)

fn main(xs: List<Int>) -> Int
  requires nonneg(xs)
  ensures result >= 0
  when true => total(xs) + up(0, len(xs))
";
    const TARGETS: &str = "\
//@ function f_total(v_xs: seq<int>): (v_result: int)
//@ function f_up(v_i: int, v_n: int): (v_result: int)
//@ decreases f_up: v_n - v_i
";
    const LEMMA: &str = "\
// Total of a list with no negative entry.
lemma TotalNonneg(xs: seq<int>)
  requires f_nonneg(xs)
  ensures f_total(xs) >= 0
  decreases |xs|
{
  if |xs| > 0 {
    TotalNonneg(xs[1..]);
  }
}
";
    const ALL_VERIFIED: &str = "Dafny program verifier finished with 3 verified, 0 errors";

    /// A companion that proves the program through a further postcondition of total.
    fn ensures_hints() -> String {
        format!("{TARGETS}//@ ensures f_total: f_nonneg(v_xs) ==> v_result >= 0\n")
    }

    /// A companion that proves the program through a lemma called in main.
    fn call_hints() -> String {
        let main = "//@ function f_main(v_xs: seq<int>): (v_result: int)";
        format!("{TARGETS}{main}\n//@ call f_main: TotalNonneg(v_xs)\n{LEMMA}")
    }

    fn program() -> Program {
        let program = parser::parse(SOURCE).expect("the source parses");
        checker::check(&program).expect("the source checks");
        program
    }

    /// A private directory with the given files, gone when the value is dropped. Its name is
    /// random, so tests and test runs never share one.
    fn directory(files: &[(&str, &str)]) -> Scratch {
        let made = Scratch::new().expect("a temporary directory");
        for (name, text) in files {
            fs::write(made.0.join(name), text).expect("a file in the temporary directory");
        }
        made
    }

    /// An executable script standing in for the backend. A shell writes it, so this process
    /// never holds it open for writing: a script that the child of a concurrent test still
    /// has open could not be started.
    fn script(directory: &Path, body: &str) -> PathBuf {
        let path = directory.join("backend.sh");
        let write = r#"printf '%s\n' "$1" > "$0" && chmod 755 "$0""#;
        let written = Command::new("/bin/sh")
            .args(["-c", write])
            .arg(&path)
            .arg(format!("#!/bin/sh\n{body}"))
            .status()
            .expect("a shell");
        assert!(written.success());
        path
    }

    fn unresolved(found: &[Evidence]) -> bool {
        !found.is_empty() && found.iter().all(|e| e.status == ProofStatus::Unresolved)
    }

    /// The message of the limit that stopped `emit`.
    fn rejection(program: &Program, companions: &[Source]) -> String {
        match emit_with(program, companions) {
            Err(stopped) if stopped.stage == Stage::Proof => stopped.message,
            other => panic!("expected a proof limit, got {other:?}"),
        }
    }

    // ---- Format, no backend ----

    #[test]
    fn hints_add_lines_and_keep_generated_lines_verbatim() {
        let program = program();
        let base = emit_with(&program, &[]).expect("emits");
        let text = emit_with(&program, &[("demo.dfy", &call_hints())]).expect("emits with hints");
        let mut rest = text.lines();
        assert!(base.lines().all(|line| rest.any(|kept| kept == line)));
        let added: Vec<&str> = text
            .lines()
            .filter(|line| !base.lines().any(|generated| generated == *line))
            .collect();
        assert!(added.iter().any(|l| l.ends_with("decreases v_n - v_i")));
        assert!(
            added
                .iter()
                .any(|l| l.starts_with("  TotalNonneg(v_xs); /*#"))
        );
        assert!(text.contains(LEMMA));
    }

    /// A lemma call cannot stand inside a branch, so it goes in front of the selection of the
    /// function's own body also when a row of that body results in a body.
    #[test]
    fn a_call_hint_stays_in_front_of_the_selection_above_a_nested_body() {
        let source = "\
fn total(xs: List<Int>) -> Int
  when len(xs) == 0 => 0
  when len(xs) > 0 =>
    when xs[0] >= 0 => xs[0] + total(xs[1:])
    when xs[0] < 0 => total(xs[1:])

fn main(xs: List<Int>) -> Int
  when true => total(xs)
";
        let hints = "\
//@ function f_total(v_xs: seq<int>): (v_result: int)
//@ call f_total: Nothing(v_xs)
lemma Nothing(xs: seq<int>)
{
}
";
        let program = parser::parse(source).expect("the source parses");
        checker::check(&program).expect("the source checks");
        let text = emit_with(&program, &[("demo.dfy", hints)]).expect("emits");
        let lines: Vec<&str> = text.lines().collect();
        let at = |wanted: &str| {
            let found = lines.iter().position(|line| line.starts_with(wanted));
            found.unwrap_or_else(|| panic!("no line starts with {wanted:?} in\n{text}"))
        };
        let call = at("  Nothing(v_xs); /*#");
        assert!(at("  assert !(g0 && g1);") < call, "{text}");
        assert_eq!(at("  if g0 then 0 else"), call + 1, "{text}");
        assert!(call < at("    var g1_0 := "), "{text}");
    }

    #[test]
    fn emit_and_verify_use_identical_source() {
        let program = program();
        let hints = ensures_hints();
        let companions = [("demo.dfy", hints.as_str())];
        let work = directory(&[]);
        let (seen, args) = (work.0.join("seen.dfy"), work.0.join("args"));
        // The relative read only works in the private directory of the run.
        let body = format!(
            "cat contract.dfy > \"{}\"\necho \"$*\" > \"{}\"\necho '{ALL_VERIFIED}'",
            seen.display(),
            args.display()
        );
        let backend = script(&work.0, &body);
        let found = verify_with(&program, &companions, Some(&backend), TIMEOUT).expect("runs");

        let emitted = emit_with(&program, &companions).expect("emits");
        assert_eq!(fs::read_to_string(seen).expect("the checked text"), emitted);
        let args = fs::read_to_string(args).expect("the arguments");
        let (source, limits) = args
            .strip_prefix("verify ")
            .and_then(|rest| rest.split_once(' '))
            .expect("verify and a source");
        assert!(source.ends_with("/contract.dfy"));
        assert_eq!(limits, "--verification-time-limit 20 --cores 1\n");
        assert!(
            !Path::new(source).exists(),
            "the private directory is removed"
        );

        assert!(found.iter().all(|e| e.status == ProofStatus::Proved));
        let hinted: Vec<&Evidence> = found
            .iter()
            .filter(|e| e.obligation.ends_with("from demo.dfy"))
            .collect();
        let functions: BTreeSet<&str> = hinted.iter().map(|e| &*e.function).collect();
        assert_eq!(functions, BTreeSet::from(["total", "up"]));
        let note = "verified for admitted inputs (checked proof hints from demo.dfy)";
        assert!(hinted.iter().all(|e| e.detail == note));
    }

    #[test]
    fn companion_with_an_absent_target_is_not_applied() {
        let program = program();
        let base = emit_with(&program, &[]).expect("emits");
        let absent = "//@ function f_absent(v_xs: seq<int>): (v_result: int)\n";
        let other = ensures_hints() + absent;
        let text = emit_with(&program, &[("other.dfy", &other)]);
        assert_eq!(text.expect("emits"), base);
    }

    #[test]
    fn mismatched_targets_fail_visibly() {
        let program = program();
        let stale = "//@ function f_total(v_xs: seq<int>): (v_result: bool)\n\
                     //@ ensures f_total: v_result\n";
        let second = "//@ function f_total(v_xs: seq<int>): (v_result: int)\n\
                      //@ decreases f_total: |v_xs|\n";
        let cases = [
            (
                stale,
                "proof hint rejected: bad.dfy is stale, \
                 f_total is now f_total(v_xs: seq<int>): (v_result: int)",
            ),
            (
                second,
                "proof hint rejected: bad.dfy gives f_total a second measure",
            ),
        ];
        for (text, message) in cases {
            let companions = [("bad.dfy", text)];
            assert_eq!(rejection(&program, &companions), message);
            let found = verify_with(&program, &companions, None, TIMEOUT).expect("no fault");
            let expected = Evidence {
                function: "total".to_string(),
                obligation: "proof hints".to_string(),
                line: 5,
                status: ProofStatus::Unresolved,
                detail: message.to_string(),
            };
            assert_eq!(found, [expected]);
        }
    }

    /// The function has no generated measure, so one companion may give it one. A second
    /// companion that does the same is refused like a companion that adds a measure to a
    /// function that already has a generated one.
    #[test]
    fn a_second_measure_from_another_companion_is_rejected() {
        let program = program();
        let measure = "//@ function f_up(v_i: int, v_n: int): (v_result: int)\n\
                       //@ decreases f_up: v_n - v_i\n";
        assert!(emit_with(&program, &[("a.dfy", measure)]).is_ok());

        let twice = [("a.dfy", measure), ("b.dfy", measure)];
        let message = "proof hint rejected: b.dfy gives f_up a second measure";
        assert_eq!(rejection(&program, &twice), message);
        let found = verify_with(&program, &twice, None, TIMEOUT).expect("no fault");
        let expected = Evidence {
            function: "up".to_string(),
            obligation: "proof hints".to_string(),
            line: 9,
            status: ProofStatus::Unresolved,
            detail: message.to_string(),
        };
        assert_eq!(found, [expected]);
    }

    #[test]
    fn a_rejected_companion_leaves_one_unresolved_item() {
        let assume = "//@ function f_total(v_xs: seq<int>): (v_result: int)\n\
                      lemma L()\n  ensures false\n{\n  assume false;\n}\n";
        let companions = [("bad.dfy", assume)];
        let found = verify_with(&program(), &companions, None, TIMEOUT).expect("no fault");
        let expected = Evidence {
            function: "proof hints".to_string(),
            obligation: "proof hints".to_string(),
            line: 1,
            status: ProofStatus::Unresolved,
            detail: "proof hint rejected: bad.dfy: assume is not allowed in a companion"
                .to_string(),
        };
        assert_eq!(found, [expected]);
    }

    /// A file that is added to the reviewed directory and not listed would be left out without
    /// a message, and one that fails lint would withhold every proof.
    #[test]
    fn every_reviewed_companion_is_built_in() {
        let reviewed = Path::new(env!("CARGO_MANIFEST_DIR")).join("proofs");
        let mut files = BTreeSet::new();
        for entry in fs::read_dir(reviewed).expect("the reviewed directory") {
            let entry = entry.expect("an entry");
            let kind = entry.file_type().expect("its type");
            assert!(kind.is_file(), "{:?} is not a regular file", entry.path());
            files.insert(entry.file_name().into_string().expect("a plain name"));
        }
        let listed: Vec<&str> = COMPANIONS.iter().map(|(name, _)| *name).collect();
        assert_eq!(listed, files.iter().collect::<Vec<_>>());
        for (name, text) in COMPANIONS {
            if let Err(rejected) = hints::parse(name, text) {
                panic!("{rejected}");
            }
        }
    }

    #[test]
    fn related_postcondition_beats_incidental_assert_on_the_same_line() {
        let tag = |obligation: &str, line, role| Tag {
            function: Name::from("f"),
            obligation: obligation.to_string(),
            line,
            role,
        };
        let tags = [
            tag("value built here satisfies its type", 3, Role::Assert),
            tag("ensures clause 1", 2, Role::Ensures),
        ];
        let layout = Layout {
            ids: HashMap::from([(5, vec![0]), (2, vec![1])]),
            starts: vec![1],
            owners: vec!["f"],
        };
        let error = |message: &str| BackendError {
            line: 5,
            message: message.to_string(),
            related: vec![2],
        };
        let post = error("a postcondition could not be proved on this return path");
        assert_eq!(blame(&tags, &layout, &post), 1);
        assert_eq!(blame(&tags, &layout, &error("assertion might not hold")), 0);
    }

    /// The assertion that a divisor satisfies the type of its list shares its line with the
    /// obligation around it. Its own failure is blamed on it, and every other error of the
    /// line as if it were not there: on the guard, or on the body for the result of a row.
    #[test]
    fn a_divisor_from_a_list_is_blamed_where_a_read_out_of_range_is() {
        let tag = |obligation: &str, role| Tag {
            function: Name::from("f"),
            obligation: obligation.to_string(),
            line: 1,
            role,
        };
        let tags = [
            tag(RESULTS, Role::Body),
            tag("element satisfies its type", Role::Divisor),
            tag("guard of row 1 is defined", Role::Assert),
            tag("element satisfies its type", Role::Divisor),
        ];
        let layout = Layout {
            ids: HashMap::from([(1, vec![0]), (3, vec![1, 2]), (5, vec![3])]),
            starts: vec![1],
            owners: vec!["f"],
        };
        let blamed = |line: usize, message: &str| {
            let error = BackendError {
                line,
                message: message.to_string(),
                related: Vec::new(),
            };
            blame(&tags, &layout, &error)
        };
        assert_eq!(blamed(3, ELEMENT), 1);
        assert_eq!(blamed(3, DIVISOR), 2);
        assert_eq!(blamed(3, "index out of range"), 2);
        assert_eq!(blamed(5, ELEMENT), 3);
        assert_eq!(blamed(5, DIVISOR), 0);
        assert_eq!(blamed(5, "index out of range"), 0);
    }

    #[test]
    fn without_a_backend_nothing_is_proved() {
        let found = verify_with(&program(), &[], None, TIMEOUT).expect("no fault");
        let note = "no verification backend found, set the BACKEND variable";
        assert!(unresolved(&found) && found.iter().all(|e| e.detail == note));
    }

    #[test]
    fn a_backend_that_cannot_be_started_proves_nothing() {
        let work = directory(&[]);
        let missing = work.0.join("no-such-backend");
        let (errors, ending) = run(&missing, "text", TIMEOUT).expect("no fault");
        let expected = "the backend could not be started: No such file or directory";
        assert!(errors.is_empty());
        assert_eq!(ending, Ending::Silent(expected.to_string()));
    }

    #[test]
    fn a_backend_of_another_version_is_named() {
        let work = directory(&[]);
        let warning = |body: &str| {
            let backend = script(&work.0, body);
            version_warning_of(&backend, VERSION_TIMEOUT)
        };
        assert_eq!(warning("echo 4.11.0"), None);
        assert_eq!(warning("test \"$*\" = --version && echo 4.11.0+abc"), None);
        for (body, found) in [
            ("echo 4.11.01", "answers --version with '4.11.01'"),
            ("echo 4.9.0", "answers --version with '4.9.0'"),
            ("exit 0", "does not name its version"),
            ("echo 4.11.0; exit 1", "does not name its version"),
        ] {
            let text = warning(body).expect("a warning");
            assert!(text.contains(found), "{body}: {text}");
        }
        assert_eq!(
            version_warning_of(&work.0.join("missing"), VERSION_TIMEOUT),
            None
        );
    }

    /// Only exit code zero, no reported error and the summary of a full success count.
    #[test]
    fn a_result_the_backend_did_not_give_is_not_trusted() {
        let work = directory(&[]);
        let cases = [
            (format!("echo '{ALL_VERIFIED}'"), Ending::Verified),
            (format!("echo '{ALL_VERIFIED}'\nexit 4"), Ending::Failed),
            ("exit 0".to_string(), Ending::Failed),
            (
                "echo 'Dafny program verifier finished with 0 verified, 0 errors'".to_string(),
                Ending::Failed,
            ),
            (
                format!("echo \"$2(3,1): Error: assertion might not hold\"\necho '{ALL_VERIFIED}'"),
                Ending::Failed,
            ),
            ("kill -9 $$".to_string(), Ending::Internal),
            (
                format!("echo '{NO_TRIGGER}'\necho '{ALL_VERIFIED}'\nexit 2"),
                Ending::Untriggered,
            ),
        ];
        for (body, expected) in cases {
            let backend = script(&work.0, &body);
            let (_, ending) = run(&backend, "text", TIMEOUT).expect("no fault");
            assert_eq!(ending, expected, "{body}");
        }
    }

    /// The summary must be the whole last line. Text around it, or a count that is no
    /// positive number, means the backend said something else.
    #[test]
    fn only_a_whole_summary_line_counts_as_success() {
        assert!(all_verified(ALL_VERIFIED));
        assert!(all_verified(
            "Dafny program verifier finished with 120 verified, 0 errors"
        ));
        let others = [
            format!("note: {ALL_VERIFIED}"),
            format!("{ALL_VERIFIED}, 1 time out"),
            format!("{ALL_VERIFIED} {ALL_VERIFIED}"),
            "program verifier finished with 3 verified, 0 errors".to_string(),
            "Dafny program verifier finished with 3 verified, 10 errors".to_string(),
            "Dafny program verifier finished with 3 verified".to_string(),
            "Dafny program verifier finished with 03 verified, 0 errors".to_string(),
            "Dafny program verifier finished with  verified, 0 errors".to_string(),
            "Dafny program verifier finished with -3 verified, 0 errors".to_string(),
        ];
        for line in others {
            assert!(!all_verified(&line), "{line}");
        }
    }

    #[test]
    fn backend_errors_are_blamed_and_its_directory_is_scrubbed() {
        let work = directory(&[]);
        // One error on the line of the guarantee of main, one on a call with the violated
        // precondition as its related location, then a last line that names the source.
        let body = "\
at() { grep -n \"$1\" \"$2\" | tail -1 | cut -d: -f1; }
echo \"$2($(at 'ensures (v_result >= 0)' \"$2\"),3): Error: a postcondition could not be proved\"
echo \"$2($(at 'assert g0;' \"$2\"),3): Error: a precondition for this call could not be proved\"
echo \"$2($(at 'requires f_nonneg' \"$2\"),3): Related location: this is the precondition\"
echo \"$2: 2 problems\"
exit 4";
        let backend = script(&work.0, body);
        let found = verify_with(&program(), &[], Some(&backend), TIMEOUT).expect("no fault");
        assert!(unresolved(&found));
        let detail = |obligation: &str| {
            let of_main = |e: &&Evidence| e.function == "main" && e.obligation == obligation;
            found.iter().find(of_main).map(|e| &*e.detail)
        };
        assert_eq!(
            detail("ensures clause 1"),
            Some("a postcondition could not be proved")
        );
        assert_eq!(
            detail("every valid input hits a row"),
            Some(
                "a precondition for this call could not be proved \
                 (see main callers establish requires clause 1, source line 16)"
            )
        );
        // A line without a cause names the two that have one and nothing the backend said.
        assert_eq!(
            detail("guard of row 1 is defined"),
            Some(
                "the program is not proved. Failed: \
                 main every valid input hits a row (line 15), main ensures clause 1 (line 17)"
            )
        );
    }

    #[test]
    fn a_backend_out_of_time_is_stopped_and_collected() {
        let work = directory(&[]);
        let pid = work.0.join("pid");
        let body = format!("echo $$ > \"{}\"\nexec sleep 60", pid.display());
        let backend = script(&work.0, &body);
        let started = Instant::now();
        let (errors, ending) = run(&backend, "text", Duration::from_secs(1)).expect("no fault");
        assert!(errors.is_empty());
        let expected = "the backend ran out of time after 1 seconds";
        assert_eq!(ending, Ending::Silent(expected.to_string()));
        assert!(started.elapsed() < Duration::from_secs(30));
        // Signal 0 only asks whether the process exists.
        let pid = fs::read_to_string(pid).expect("the backend started");
        let alive = Command::new("/bin/sh")
            .args(["-c", &format!("kill -0 {} 2>/dev/null", pid.trim())])
            .status()
            .expect("a shell");
        assert!(!alive.success(), "the backend is still running");
    }

    #[test]
    fn a_backend_is_looked_up_like_a_command() {
        let work = directory(&[("tool", ""), ("plain", "")]);
        let (tool, plain) = (work.0.join("tool"), work.0.join("plain"));
        fs::set_permissions(&tool, fs::Permissions::from_mode(0o755)).expect("permissions");
        fs::set_permissions(&plain, fs::Permissions::from_mode(0o644)).expect("permissions");
        let search = env::join_paths([Path::new("/no/such/directory"), &work.0]).expect("a path");
        let search = Some(search.as_os_str());

        assert_eq!(which(Path::new("tool"), search), Some(tool.clone()));
        assert_eq!(which(Path::new("plain"), search), None, "not executable");
        assert_eq!(which(Path::new("tool"), Some(OsStr::new(""))), None);
        assert_eq!(
            which(&tool, None),
            Some(tool.clone()),
            "a path is taken as given"
        );
        assert_eq!(which(&work.0, None), None, "a directory is no command");
        assert_eq!(absolute(Path::new("/a/./b/../c")), Path::new("/a/c"));
    }

    // ---- What the report says about a failure ----

    /// A recursive function with a cursor, one whose two calls need two terms, one whose
    /// calls fit no shape and one whose call passes a list a helper ensures to be shorter.
    const MEASURED: &str = "\
fn scan(xs: List<Int>, i: Int) -> Int
  when i >= len(xs) => 0
  when i < len(xs) => xs[i] + scan(xs, i + 1)

fn walk(held: List<Int>, n: Int) -> Int
  when len(held) == 0 and n <= 0 => 0
  when len(held) > 0 => walk(held[1:], n)
  when len(held) == 0 and n > 0 => walk(held, n - 1)

fn up(i: Int, n: Int) -> Int
  when i >= n => 0
  when i < n => 1 + up(i + 1, n)

fn rest(xs: List<Int>) -> List<Int>
  requires len(xs) > 0
  ensures len(result) < len(xs)
  when true => xs[1:]

fn count(xs: List<Int>) -> Int
  when len(xs) == 0 => 0
  when len(xs) > 0 => 1 + count(rest(xs))

fn main(xs: List<Int>) -> Int
  when true => scan(xs, 0) + walk(xs, 3) + up(0, 3) + count(xs)
";

    /// A body under the second row, and three guarantees to fail in three places.
    const NESTED: &str = "\
fn pick(n: Int, m: Int) -> Int
  ensures result >= 0
  ensures result <= 9
  ensures result != 5
  when n < 0 => 0
  when n >= 0 =>
    when m > 0 => 1
    when m <= 0 => 0 - 1

fn main(n: Int) -> Int
  when true => pick(n, n)
";

    fn checked(source: &str) -> Program {
        let program = parser::parse(source).expect("the source parses");
        checker::check(&program).expect("the source checks");
        program
    }

    /// What `prove` reports for the program when the backend is the script `body`. The script
    /// finds a line of the generated text with `at PATTERN "$2"`.
    fn reported(program: &Program, proofs: &[Source], body: &str) -> Vec<Evidence> {
        let work = directory(&[]);
        let at = r#"at() { grep -n "$1" "$2" | tail -1 | cut -d: -f1; }"#;
        let backend = script(&work.0, &format!("{at}\n{body}"));
        verify_with(program, proofs, Some(&backend), TIMEOUT).expect("no fault")
    }

    fn detail_of<'a>(found: &'a [Evidence], function: &str, obligation: &str) -> &'a str {
        let wanted = |e: &&Evidence| e.function == function && e.obligation == obligation;
        let hit = found.iter().find(wanted);
        hit.map_or_else(|| panic!("no {function} {obligation}"), |e| &*e.detail)
    }

    fn tag(function: &str, obligation: &str, line: u32) -> Tag {
        Tag {
            function: Name::from(function),
            obligation: obligation.to_string(),
            line,
            role: Role::Assert,
        }
    }

    /// A line without a cause names what the backend failed: in source order whatever order
    /// the errors came in, three by name, and the others only counted.
    #[test]
    fn a_line_without_a_cause_names_the_first_three_failures_in_source_order() {
        let tags = [
            tag("f", "a", 9),
            tag("g", "b", 3),
            tag("h", "c", 5),
            tag("k", "d", 3),
            tag("z", "e", 1),
        ];
        let failed = |blamed: &[usize]| note(&Ending::Failed, &tags, blamed);
        let text = |list: &str| Some(format!("the program is not proved. Failed: {list}"));
        assert_eq!(failed(&[0]), text("f a (line 9)"));
        assert_eq!(failed(&[0, 1]), text("g b (line 3), f a (line 9)"));
        let three = text("g b (line 3), h c (line 5), f a (line 9)");
        assert_eq!(failed(&[0, 1, 2]), three);
        assert_eq!(failed(&[2, 0, 1]), three);
        // Two obligations of one line keep the order of the report.
        let four = text("g b (line 3), k d (line 3), h c (line 5) and 1 more");
        assert_eq!(failed(&[3, 2, 1, 0]), four);
        let five = text("z e (line 1), g b (line 3), k d (line 3) and 2 more");
        assert_eq!(failed(&[0, 1, 2, 3, 4]), five);
    }

    /// A run that failed without an error the tool can place claims no failed obligation.
    /// A run that gave no report, or not a whole one, keeps its own reason, and only a run
    /// that verified has none.
    #[test]
    fn a_line_without_a_cause_claims_no_more_than_the_backend_said() {
        let tags = [tag("f", "a", 9)];
        let unplaced = "the program is not proved. The backend named no obligation";
        assert_eq!(note(&Ending::Failed, &tags, &[]).as_deref(), Some(unplaced));
        // A number that is no tag names nothing.
        assert_eq!(
            note(&Ending::Failed, &tags, &[7]).as_deref(),
            Some(unplaced)
        );
        assert_eq!(note(&Ending::Verified, &tags, &[0]), None);
        let silent = Ending::Silent("the backend ran out of time after 300 seconds".to_string());
        assert_eq!(
            note(&silent, &tags, &[0]).as_deref(),
            Some("the backend ran out of time after 300 seconds")
        );
        assert_eq!(
            note(&Ending::Internal, &tags, &[0]).as_deref(),
            Some("the backend failed internally")
        );
        assert_eq!(
            note(&Ending::Untriggered, &tags, &[0]).as_deref(),
            Some(
                "the program is not proved. \
                 The backend cannot use the test of an all or any in this program."
            )
        );
    }

    /// The backend ends with a line of its own and an exit code. Neither is in the report,
    /// and an error on a line with no obligation is the failure of the program as a whole.
    #[test]
    fn the_report_holds_no_summary_and_no_exit_code_of_the_backend() {
        let body = "\
echo \"$2(2,1): Error: something is wrong\"
echo 'Dafny program verifier finished with 3 verified, 1 error'
exit 4";
        let found = reported(&program(), &[], body);
        assert!(unresolved(&found));
        let whole = "generated code verifies without assumptions";
        assert_eq!(detail_of(&found, "<program>", whole), "something is wrong");
        let note = format!("the program is not proved. Failed: <program> {whole} (line 1)");
        for e in found.iter().filter(|e| e.obligation != whole) {
            assert_eq!(e.detail, note, "{}", e.obligation);
        }

        let found = reported(&program(), &[], "echo 'something broke'\nexit 3");
        let note = "the program is not proved. The backend named no obligation";
        assert!(unresolved(&found) && found.iter().all(|e| e.detail == note));
    }

    /// The measure is kept the way the contract language writes it, next to the generated
    /// one, and a function whose calls fit no shape has none.
    #[test]
    fn a_proposed_measure_is_kept_in_the_contract_language() {
        let program = checked(MEASURED);
        let mut generator = Gen::new(&program);
        let text = generator.render().expect("renders");
        let proposed = |name: &str| match generator.measures.get(name) {
            Some(Measure::Proposed(measure)) => Some(measure.as_str()),
            Some(Measure::Companion(_)) | None => None,
        };
        assert_eq!(proposed("scan"), Some("len(xs) - i"));
        assert_eq!(proposed("walk"), Some("len(held), n"));
        assert_eq!(proposed("up"), None);
        assert_eq!(proposed("count"), Some("len(xs)"));
        assert_eq!(proposed("main"), None);
        assert!(text.contains(" decreases |v_xs| - v_i\n"), "{text}");
        assert!(text.contains(" decreases |v_held|, v_n\n"), "{text}");
        assert!(text.contains(" decreases |v_xs|\n"), "{text}");
    }

    /// A termination failure names the measure that was tried and never a clause of the
    /// backend. Two errors about one function give one reason.
    #[test]
    fn a_termination_failure_names_the_measure_that_was_tried() {
        let body = "\
echo \"$2($(at 'f_scan(v_xs, (v_i' \"$2\"),9): Error: cannot prove termination; try supplying a decreases clause\"
echo \"$2($(at 'f_scan(v_xs, (v_i' \"$2\"),9): Error: decreases expression at index 0 must be bounded below by 0\"
echo \"$2($(at 'f_walk(v_held, (v_n' \"$2\"),9): Error: decreases expression must be bounded below by 0\"
echo \"$2($(at 'f_up((v_i' \"$2\"),9): Error: cannot prove termination; try supplying a decreases clause\"
echo \"$2($(at 'f_count(f_rest' \"$2\"),9): Error: decreases clause might not decrease\"
exit 4";
        let found = reported(&checked(MEASURED), &[], body);
        assert!(unresolved(&found));
        let termination = |function: &str| detail_of(&found, function, "termination");
        assert_eq!(
            termination("count"),
            "termination is not shown. The measure tried is len(xs)"
        );
        assert_eq!(
            termination("scan"),
            "termination is not shown. The measure tried is len(xs) - i"
        );
        assert_eq!(
            termination("walk"),
            "termination is not shown. The measure tried is len(held), n"
        );
        assert_eq!(
            termination("up"),
            "termination is not shown. No measure was found"
        );
        assert!(found.iter().all(|e| !e.detail.contains("decreases")));
    }

    /// A measure from a companion is named by its companion, for the function that got it
    /// and for what the companion declares itself.
    #[test]
    fn a_termination_failure_names_the_companion_that_gave_the_measure() {
        let body = "\
echo \"$2($(at 'f_up((v_i' \"$2\"),9): Error: decreases expression might not decrease\"
echo \"$2($(at 'TotalNonneg(xs' \"$2\"),4): Error: cannot prove termination; try supplying a decreases clause\"
exit 4";
        let found = reported(&program(), &[("demo.dfy", &call_hints())], body);
        assert!(unresolved(&found));
        assert_eq!(
            detail_of(&found, "up", "termination"),
            "termination is not shown with the measure of demo.dfy \
             (checked proof hints from demo.dfy)"
        );
        assert_eq!(
            detail_of(&found, "demo.dfy", "companion declarations verify"),
            "termination is not shown with the measure of demo.dfy"
        );
    }

    /// The backend names a result by its line. The report names the row of that line: the
    /// innermost one for a body under a row, and the row around that body for its opening
    /// line. A result on a line of no row, here one below every row of the function, keeps
    /// the wording of the backend.
    #[test]
    fn a_failed_guarantee_names_the_innermost_row_of_its_result() {
        let failed = "Error: a postcondition could not be proved on this return path";
        let post = "Related location: this is the postcondition that could not be proved";
        let body = format!(
            "\
echo \"$2($(at '^    (0 - 1)$' \"$2\"),4): {failed}\"
echo \"$2($(at 'ensures (v_result >= 0)' \"$2\"),3): {post}\"
echo \"$2($(at 'ghost function f_main' \"$2\"),3): {failed}\"
echo \"$2($(at 'ensures (v_result <= 9)' \"$2\"),3): {post}\"
echo \"$2($(at '^  ($' \"$2\"),2): {failed}\"
echo \"$2($(at 'ensures (v_result != 5)' \"$2\"),3): {post}\"
exit 4"
        );
        let found = reported(&checked(NESTED), &[], &body);
        assert!(unresolved(&found));
        let clause = |number: u32| detail_of(&found, "pick", &format!("ensures clause {number}"));
        assert_eq!(
            clause(1),
            "a postcondition could not be proved for row 2 (line 8)"
        );
        assert_eq!(
            clause(2),
            "a postcondition could not be proved on this return path"
        );
        assert_eq!(
            clause(3),
            "a postcondition could not be proved for row 2 (line 6)"
        );
    }

    /// The place of every row is the lines of its result in the text the backend reads, also
    /// below the lines a companion adds in front of them.
    #[test]
    fn the_place_of_a_row_is_where_its_result_stands() {
        let source = "\
fn total(xs: List<Int>) -> Int
  when len(xs) == 0 => 0
  when len(xs) > 0 =>
    when xs[0] >= 0 => xs[0] + total(xs[1:])
    when xs[0] < 0 => total(xs[1:])

fn main(xs: List<Int>) -> Int
  when true => total(xs)
";
        let hints = "\
//@ function f_total(v_xs: seq<int>): (v_result: int)
//@ function f_main(v_xs: seq<int>): (v_result: int)
//@ ensures f_total: true
//@ call f_total: Nothing(v_xs)
//@ call f_main: Nothing(v_xs)
lemma Nothing(xs: seq<int>)
{
}
";
        // The row, its source line, and the first and the last line of its result.
        let expected = [
            (1, 2, "  if g0 then 0 else", "  if g0 then 0 else"),
            (2, 3, "  (", "  )"),
            (
                1,
                4,
                "    if g1_0 then (v_xs[0] + f_total(v_xs[1..])) else",
                "    if g1_0 then (v_xs[0] + f_total(v_xs[1..])) else",
            ),
            (2, 5, "    f_total(v_xs[1..])", "    f_total(v_xs[1..])"),
            (1, 8, "  f_total(v_xs)", "  f_total(v_xs)"),
        ];
        let program = checked(source);
        for proofs in [&[][..], &[("demo.dfy", hints)]] {
            let mut generator = Gen::new(&program);
            let text = super::source(&mut generator, proofs).expect("emits");
            let lines = text::split_lines(&text);
            let places = generator.places.iter();
            let found: Vec<(usize, u32, &str, &str)> = places
                .map(|p| (p.row, p.line, lines[p.first - 1], lines[p.last - 1]))
                .collect();
            assert_eq!(found, expected, "{text}");
        }
    }

    /// A stated fact gets a lemma beside it: the requires of the function, one clause per
    /// row under the marker of `ensures result`, an empty body and no attribute. The function
    /// calls it in front of its selection. A clause of the lemma that fails is reported on
    /// `ensures result` with its row, also below the line a companion adds.
    #[test]
    fn a_stated_fact_gets_a_lemma_and_a_failed_one_names_its_row() {
        let source = "\
fn tri(n: Int) -> Int
  requires n >= 0
  when n == 0 => 0
  when n > 0 => n + tri(n - 1)

fn main(a: Int, b: Int) -> Bool
  requires 0 <= a and 0 <= b
  ensures result
  when a <= b => tri(a) <= tri(b)
  when a > b => tri(a) < tri(b)
";
        let hints = "\
//@ function f_main(v_a: int, v_b: int): (v_result: bool)
//@ call f_main: Nothing(v_a)
lemma Nothing(a: int)
{
}
";
        let failed = "Error: a postcondition could not be proved on this return path";
        let post = "Related location: this is the postcondition that could not be proved";
        let body = format!(
            "\
echo \"$2($(at 'lemma fact_main' \"$2\"),0): {failed}\"
echo \"$2($(at 'ensures ((v_a > v_b) ==>' \"$2\"),40): {post}\"
exit 4"
        );
        let program = checked(source);
        for proofs in [&[][..], &[("demo.dfy", hints)]] {
            let text = emit_with(&program, proofs).expect("emits");
            let clause = text::split_lines(&text)
                .into_iter()
                .find_map(|line| line.strip_suffix(" ensures v_result"))
                .expect("the clause of the fact");
            let lemma = format!(
                "\
/*@main*/ lemma fact_main(v_a: int, v_b: int)
  requires ((0 <= v_a) && (0 <= v_b))
{clause} ensures ((v_a <= v_b) ==> (f_tri(v_a) <= f_tri(v_b)))
{clause} ensures ((v_a > v_b) ==> (f_tri(v_a) < f_tri(v_b)))
{{
}}
"
            );
            assert!(text.contains(&lemma), "{text}");
            assert!(
                text.contains("  fact_main(v_a, v_b);\n  if g0 then"),
                "{text}"
            );
            assert_eq!(text.matches("fact_").count(), 2, "{text}");
            let found = reported(&program, proofs, &body);
            assert!(unresolved(&found));
            let detail = detail_of(&found, "main", "ensures clause 1");
            let wanted = "a postcondition could not be proved for row 2 (line 10)";
            assert!(detail.starts_with(wanted), "{detail}");
            assert_eq!(
                found.iter().filter(|e| e.detail.contains(wanted)).count(),
                1
            );
        }
    }

    /// A failure inside the backend is reported as that, on the line it is blamed on and on
    /// every other, with none of the text of the backend.
    #[test]
    fn a_failure_inside_the_backend_gives_none_of_its_text() {
        let trace = "\
echo \"$2(2,16): Error: Internal error occurred during verification: Engine had 7 errors:\"
echo ' Engine.Origin: operators are not allowed here'
echo '    at Engine.Tasks(Program program)'
echo 'Unhandled exception. System.ArgumentException: Engine had 7 errors'";
        for end in ["exit 1", "kill -6 $$"] {
            let found = reported(&program(), &[], &format!("{trace}\n{end}"));
            assert!(unresolved(&found), "{end}");
            for e in &found {
                assert_eq!(e.detail, "the backend failed internally", "{end}");
            }
        }
        // A backend that only dies says nothing else either.
        let found = reported(&program(), &[], "kill -9 $$");
        assert!(unresolved(&found));
        assert!(
            found
                .iter()
                .all(|e| e.detail == "the backend failed internally")
        );
        // An error it placed before it failed keeps its obligation and its reason.
        let body = format!(
            "echo \"$2($(at 'ensures (v_result >= 0)' \"$2\"),3): Error: this fails\"\n{trace}\nexit 1"
        );
        let found = reported(&program(), &[], &body);
        assert_eq!(detail_of(&found, "main", "ensures clause 1"), "this fails");
        assert_eq!(
            detail_of(&found, "main", "guard of row 1 is defined"),
            "the backend failed internally"
        );
    }

    /// A range test the tool finds unusable says what the backend needs, with the name of
    /// its binder, and is reported alone.
    #[test]
    fn an_unusable_range_test_names_its_binder_and_what_it_needs() {
        let program = checked(
            "fn quiet(xs: List<Int>, a: Int, b: Int, n: Int) -> Bool\n  when true => a < b\n\
             fn main(xs: List<Int>, k: Int, i: Int) -> Bool\n  \
             when true => all(r in k..i, quiet(xs, r, r + 1, len(xs)))\n",
        );
        let expected = Evidence {
            function: "main".to_string(),
            obligation: RESULTS.to_string(),
            line: 4,
            status: ProofStatus::Unresolved,
            detail: "the backend cannot use this range test. It needs r as an index, an \
                     argument or a factor in a term with no +, -, comparison or checked value \
                     in it"
                .to_string(),
        };
        let found = verify_with(&program, &[], None, TIMEOUT).expect("no fault");
        assert_eq!(found, [expected]);
    }

    /// A warning about a quantifier that `unusable` did not foresee keeps the general reason.
    #[test]
    fn an_unforeseen_warning_about_a_quantifier_keeps_the_general_reason() {
        let body = format!("echo \"$2(9,2): {NO_TRIGGER}\"\nexit 2");
        let found = reported(&program(), &[], &body);
        let note = "the program is not proved. \
                    The backend cannot use the test of an all or any in this program.";
        assert!(unresolved(&found) && found.iter().all(|e| e.detail == note));
    }

    // ---- The real backend ----

    /// Verifies the test program with the given companions and the real backend. The four tests
    /// below fail without a backend, like the recorded `prove` cases, so a green run always
    /// means the backend checked something.
    fn prove(files: &[Source]) -> Vec<Evidence> {
        let backend =
            backend().expect("a verification backend, set BACKEND or install the local one");
        verify_with(&program(), files, Some(&backend), TIMEOUT).expect("runs")
    }

    fn all_proved(found: &[Evidence]) {
        let open: Vec<&Evidence> = found
            .iter()
            .filter(|e| e.status != ProofStatus::Proved)
            .collect();
        assert!(!found.is_empty() && open.is_empty(), "{open:?}");
    }

    /// The two causes are worded in the terms of the source, and every other line names
    /// them and nothing of the backend.
    #[test]
    fn without_hints_the_program_stays_unresolved() {
        let found = prove(&[]);
        assert!(unresolved(&found));
        assert_eq!(
            detail_of(&found, "up", "termination"),
            "termination is not shown. No measure was found"
        );
        assert_eq!(
            detail_of(&found, "main", "ensures clause 1"),
            "a postcondition could not be proved for row 1 (line 18)"
        );
        let note = "the program is not proved. \
                    Failed: up termination (line 9), main ensures clause 1 (line 17)";
        let others = found.iter().filter(|e| {
            !matches!(
                (&*e.function, &*e.obligation),
                ("up", "termination") | ("main", "ensures clause 1")
            )
        });
        for e in others {
            assert_eq!(e.detail, note, "{} {}", e.function, e.obligation);
        }
    }

    #[test]
    fn ensures_and_measure_hints_prove_everything() {
        all_proved(&prove(&[("demo.dfy", &ensures_hints())]));
    }

    #[test]
    fn lemma_call_hint_proves_everything() {
        let found = prove(&[("demo.dfy", &call_hints())]);
        all_proved(&found);
        let listed = |e: &Evidence| e.obligation == "call hint 2 from demo.dfy";
        assert!(found.iter().any(listed));
    }

    /// Tests over a range or a list, each with the number of quantifiers in its translation
    /// the backend finds no term to instantiate with. The first fifteen are the shapes
    /// probed for the decision on collection operations. The 21 from the first product on
    /// came with `*`, `/`, `%`, `min` and `max`, and the 43 after them with the rule for
    /// what such a term may hold. The last 44 ask that rule of every other kind of term: a
    /// call, a read, a slice, a membership and a built value.
    const QUANTIFIED: [(&str, usize); 144] = [
        ("all(i in 0..n, i < m)", 1),
        ("all(i in 0..len(xs) - 1, xs[i + 1] > 0)", 1),
        ("any(i in 0..n, i + i == m)", 1),
        ("all(i in a..b, i != m)", 1),
        ("all(x in xs, x > 0)", 0),
        ("all(s in a..b, s in xs)", 0),
        ("any(k in 0..n, all(c in 0..n, c == k or f(c) < f(k)))", 0),
        ("all(i in 0..len(xs), all(j in 0..i, xs[j] != xs[i]))", 0),
        ("all(i in 1..len(xs), xs[i - 1] <= xs[i])", 0),
        ("any(x in xs, x > 0)", 0),
        ("all(i in 0..n, i == 0 or i > 0)", 1),
        ("all(i in 0..len(xs), xs[len(xs) - 1 - i] > 0)", 1),
        ("any(c in 0..n, f(c) > 0)", 0),
        ("all(i in 0..n, all(j in 0..n, i == j or f(i) != f(j)))", 0),
        ("all(i in 0..n, any(j in 0..n, i + j == n))", 2),
        // Every kind of read that gives a term.
        ("all(i in 0..n, i not in xs)", 0),
        ("all(i in 0..len(xs), len(xs[i:]) > 0)", 0),
        ("all(i in 0..len(xs), xs[:i] == ys)", 0),
        ("all(i in 0..n, xs[i:n] == ys)", 0),
        ("all(i in 0..n, [i] != xs)", 0),
        ("all(i in 0..n, Some(i) != o)", 0),
        ("all(i in 0..n, R { a = i, items = xs } != r)", 0),
        ("all(i in 0..n, (r with a = i) == r)", 0),
        ("all(i in 0..n, has(xs, i))", 0),
        // Reads that give none.
        ("all(i in 0..n, i in 0..m)", 1),
        ("all(i in 0..n, m in i..n)", 1),
        ("all(i in 0..n, f(i + 1) > 0)", 1),
        ("all(i in 0..n, -i in xs)", 1),
        ("all(i in 0..n, all(j in i..n, f(j) > 0))", 1),
        ("all(i in 0..n, true)", 1),
        // A quantifier over a list always has a term.
        ("all(x in xs, n > 0)", 0),
        ("all(x in xs[m + 1:], x > 0)", 0),
        ("any(x in xs[m + 1:] + ys, x > 0)", 0),
        ("all(line in lines, all(x in line, x > 0))", 0),
        ("all(line in lines, all(i in 0..len(line), line[i] > 0))", 0),
        ("any(line in lines, any(i in 0..n, has(line, i)))", 0),
        // A product, a quotient or a remainder that holds the name gives a term, whichever
        // side the name stands on and also with the assertion in front of a division.
        ("all(i in 0..n, i * 2 < m)", 0),
        ("all(i in 0..n, m * i < m)", 0),
        ("all(i in 0..n, i * i < m)", 0),
        ("all(i in 0..n, i / 2 < m)", 0),
        ("all(i in 0..n, i % 2 == 0)", 0),
        ("all(i in 0..n, m > 0 implies i % m == 0)", 0),
        ("all(i in 1..n, m / i >= 0)", 0),
        ("all(i in 0..n, i * 2 + 1 < m)", 0),
        ("all(i in 0..n, f(i * 2) > 0)", 0),
        ("all(i in 0..len(xs), xs[i % len(xs)] > 0)", 0),
        // Further in, the name gives none: under `+`, `-` or a minus sign inside the
        // product, or on the other side of a comparison.
        ("all(i in 0..n, (i + 1) * 2 < m)", 1),
        ("all(i in 0..n, -i * 2 < m)", 1),
        ("all(i in 0..n, m % (i + 1) < 5)", 1),
        ("all(i in 0..n, m / 3 < i)", 1),
        // `min` and `max` are a comparison and a choice, so they give none, alone or as an
        // operand or an argument.
        ("all(i in 0..n, min(i, m) >= 0)", 1),
        ("all(i in 0..n, max(m, i) >= 0)", 1),
        ("all(i in 0..n, f(min(i, m)) > 0)", 1),
        ("all(i in 0..n, min(i, m) * 2 > 0)", 1),
        ("all(i in 0..n, has(xs, max(i, 0) / 2))", 1),
        // A read that gives a term keeps giving it inside them.
        ("all(i in 0..n, min(f(i), m) > 0)", 0),
        ("all(i in 0..n, max(i * 2, m) > 0)", 0),
        // A product, a quotient or a remainder is no term when something in it spoils it: a
        // sum, a difference, a minus sign on a name, `min` or `max`, a division by anything
        // but a positive literal, a comparison, a connective, a quantifier, a test with `is`
        // that is negated or names two constructors, a checked read of a refined element or
        // a built value of a refined type.
        ("all(i in 0..n, i * (m + 1) >= 0)", 1),
        ("all(i in 0..n, (m - a) * i < b)", 1),
        ("all(i in 0..n, i * -m < b)", 1),
        ("all(i in 1..n, i / (m + 1) < b)", 1),
        ("all(i in 0..n, i % (len(xs) + 1) < b)", 1),
        ("all(i in 0..n, i * min(m, a) < b)", 1),
        ("all(i in 0..n, i * (m / a) < b)", 1),
        ("all(i in 0..n, i * (m / 0) < b)", 1),
        ("all(i in 0..n, i % (m % a) < b)", 1),
        ("all(i in 0..n, i * f(m + 1) < b)", 1),
        ("all(i in 0..n, i * xs[m + 1] < b)", 1),
        ("all(i in 0..n, xs[i * (m + 1)] > 0)", 1),
        ("all(i in 0..n, (i * (m + 1)) / 2 < a)", 1),
        ("all(i in 0..n, i * t(m, m > 0) < b)", 1),
        ("all(i in 0..n, i * t(m, m > 0 and a > 0) < b)", 1),
        ("all(i in 0..n, i * t(m, not has(xs, m)) < b)", 1),
        ("all(i in 0..n, i * t(m, m in 0..a) < b)", 1),
        ("all(i in 0..n, i * t(m, all(x in xs, x > 0)) < b)", 1),
        ("all(i in 0..n, i * t(m, has(xs, m) and has(ys, m)) < b)", 1),
        ("all(i in 0..n, i * t(m, has(xs, m) or has(ys, m)) < b)", 1),
        (
            "all(i in 0..n, i * t(m, has(xs, m) implies has(ys, m)) < b)",
            1,
        ),
        ("all(i in 0..n, i * t(m, any(x in xs, has(ys, x))) < b)", 1),
        ("all(i in 0..n, i * t(m, o is not Some(_)) < b)", 1),
        ("all(i in 0..n, i * len(lines[0]) < b)", 1),
        ("all(i in 0..n, i * len([Wrap(m)]) < b)", 1),
        ("all(i in 0..n, i * t(m, nn is Box(Some(_))) < b)", 1),
        // Nor is it one when it reads a name bound by a test between it and its binder.
        ("all(i in 0..n, all(j in 0..m, i * j >= 0))", 1),
        ("all(i in 0..n, all(x in xs, i * x >= 0))", 1),
        (
            "any(i in 0..n, all(j in 0..n, j * i >= 0 implies f(j) > 0))",
            1,
        ),
        // What spoils nothing: a product, a division by a positive literal, a literal with a
        // minus sign, a call, a read, a slice, a joined list, a membership in a list and a
        // test with `is`. A name bound outside the binder spoils nothing either, nor does a
        // term that stands in the range of an inner test.
        ("all(i in 0..n, i * (m * a) < b)", 0),
        ("all(i in 0..n, i * (m / 2) < b)", 0),
        ("all(i in 0..n, i * -2 < b)", 0),
        ("all(i in 0..n, i * f(m) < b)", 0),
        ("all(i in 0..n, i * xs[m] < b)", 0),
        ("all(i in 0..n, i * len(xs[1:] + ys) < b)", 0),
        ("all(i in 0..n, i * t(m, m in xs) < b)", 0),
        ("all(i in 0..n, i * t(m, o is Some(_)) < b)", 0),
        ("all(i in 0..n, i * t(m, nn is Box(_)) < b)", 0),
        ("all(i in 0..n, i * len([Some(m)]) < b)", 0),
        ("all(i in 0..n, (i * 3) * (m + 1) < a)", 0),
        ("all(i in 0..n, i / 0 < m)", 0),
        ("all(x in xs, all(i in 0..n, i * x >= 0))", 0),
        ("all(i in 0..n, all(j in i * 2..m, f(j) > 0))", 0),
        // A call is no term when an argument spoils it: a sum, a difference, a comparison,
        // a connective, a negated test, `min` or a slice from a sum.
        ("all(k in a..b, quiet(xs, k, k + 1, len(xs)))", 1),
        ("all(i in 0..n, t(i, m > 0) >= 0)", 1),
        ("all(i in 0..n, pair(i, m - 1) >= 0)", 1),
        ("all(i in 0..n, t(i, has(xs, m) and has(ys, m)) >= 0)", 1),
        ("all(i in 0..n, t(i, o is not Some(_)) >= 0)", 1),
        ("all(i in 0..n, pair(i, min(m, a)) >= 0)", 1),
        ("all(i in 0..n, has(xs[m + 1:], i))", 1),
        ("all(i in 0..n, pair(i, m / a) >= 0)", 1),
        ("all(i in 0..n, pair(i, -m) >= 0)", 1),
        // What spoils nothing in a call, and a second call that the backend can use.
        ("all(k in a..b, quiet(xs, k, m, len(xs)))", 0),
        ("all(i in 0..n, t(i, has(xs, m)) >= 0)", 0),
        ("all(i in 0..n, t(i, o is Some(_)) >= 0)", 0),
        ("all(i in 0..n, has(xs + ys, i))", 0),
        ("all(i in 0..n, pair(i, m * a) >= 0)", 0),
        ("all(i in 0..n, pair(i, -2) >= 0)", 0),
        ("all(i in 0..n, f(i) > min(m, a))", 0),
        ("all(i in 0..n, f(i) + f(i + 1) > 0)", 0),
        ("all(i in 0..n, has(xs, i) and t(i, m > 0) > 0)", 0),
        // A read by position, with the list or the position spoiled.
        ("all(i in 0..n, xs[m + 1:][i] > 0)", 1),
        ("all(i in 0..len(lines[m]), lines[m][i] > 0)", 1),
        ("all(i in 0..len(xs), xs[i] > xs[m + 1])", 0),
        ("all(i in 0..len(lines), len(lines[i]) > 0)", 0),
        ("all(i in 0..n, xs[1:][i] > 0)", 0),
        // A slice.
        ("all(i in 0..n, xs[i:m + 1] == ys)", 1),
        ("all(i in 0..n, xs[m - 1:i] == ys)", 1),
        ("all(i in 0..n, xs[:i] == ys[:m - 1])", 0),
        ("all(i in 0..n, xs[i:] == ys[m + 1:])", 0),
        // A membership in a list.
        ("all(i in 0..n, i in xs[m + 1:])", 1),
        ("all(i in 0..n, i not in xs[m + 1:])", 1),
        ("all(i in 0..n, i in [m, m + 1])", 1),
        ("all(i in 0..n, i in xs + ys)", 0),
        ("all(i in 0..n, (i in xs) == (m > 0))", 0),
        // A list, a record or a variant being built.
        ("all(i in 0..n, [i, m + 1] != xs)", 1),
        ("all(i in 0..n, R { a = i, items = xs[m + 1:] } != r)", 1),
        ("all(i in 0..n, (r with a = i) == (r with a = m + 1))", 0),
        ("all(i in 0..n, [i] + xs[m + 1:] != ys)", 0),
        ("all(i in 0..n, [i, m * 2] != xs)", 0),
        ("all(i in 1..n, len([Wrap(i)]) > 0)", 0),
        // A term of any kind that reads a name bound between it and its binder.
        ("all(i in 0..n, all(j in 0..n, pair(i, j) >= i))", 1),
        ("all(i in 0..n, all(x in xs, pair(i, x) > 0))", 1),
        ("all(i in 0..n, any(j in 0..m, xs[i:j] == ys))", 1),
        ("all(i in 0..n, all(j in 0..m, [i, j] != xs))", 1),
        (
            "all(i in 0..n, all(j in 0..m, pair(i, j) >= 0 and f(i) > 0))",
            0,
        ),
        (
            "all(i in 0..n, all(x in xs, has(ys, i) or pair(i, x) > 0))",
            0,
        ),
    ];

    /// The function around each quantifier the real backend reports as having no trigger.
    fn untriggered(text: &str) -> Vec<String> {
        let backend =
            backend().expect("a verification backend, set BACKEND or install the local one");
        let work = directory(&[(SOURCE_NAME, text)]);
        let run = Command::new(backend)
            .arg("verify")
            .arg(work.0.join(SOURCE_NAME))
            .args(["--verification-time-limit", &SECONDS.to_string()])
            .args(["--cores", "1"])
            .output()
            .expect("the backend runs");
        let printed = String::from_utf8_lossy(&run.stdout) + String::from_utf8_lossy(&run.stderr);
        let layout = layout(text);
        let owner = |line: usize| {
            let before = layout.starts.partition_point(|start| *start <= line);
            layout.owners[before - 1].to_string()
        };
        printed
            .lines()
            .filter_map(|line| line.split_once(NO_TRIGGER))
            .filter_map(|(place, _)| place.strip_suffix("): "))
            .filter_map(|place| place.rsplit_once('('))
            .filter_map(|(_, position)| position.split_once(','))
            .map(|(line, _)| owner(number(line)))
            .collect()
    }

    /// The rule that finds an unusable range test in the source has to predict the backend,
    /// which is never asked about a program the rule rejects. So the backend is asked here.
    #[test]
    fn the_backend_misses_a_trigger_exactly_where_a_range_test_is_found_unusable() {
        let mut source = String::from(
            "type Word = Int where self > 0\n\
             type Line = List<Word> where len(self) > 0\n\
             type R = { a: Int, items: List<Int> }\n\
             type O = Some(Int) | None\n\
             type Q = Wrap(Word) | Bare\n\
             type N = Box(O) | Empty\n\
             fn f(c: Int) -> Int\n  when true => 0 - c\n\
             fn t(c: Int, ok: Bool) -> Int\n  when true => c\n\
             fn has(xs: List<Int>, i: Int) -> Bool\n  when true => i in xs\n\
             fn pair(c: Int, d: Int) -> Int\n  when true => c\n\
             fn quiet(xs: List<Int>, c: Int, d: Int, e: Int) -> Bool\n  when true => c < d\n\
             fn main(n: Int) -> Int\n  when true => n\n",
        );
        for (k, (test, _)) in QUANTIFIED.iter().enumerate() {
            source += &format!(
                "fn p{k}(xs: List<Int>, ys: List<Int>, lines: List<Line>, r: R, o: O, \
                 nn: N, n: Int, m: Int, a: Int, b: Int) -> Bool\n  when true => {test}\n"
            );
        }
        let program = parser::parse(&source).expect("the source parses");
        checker::check(&program).expect("the source checks");
        let text = emit_with(&program, &[]).expect("emits");
        let warned = untriggered(&text);
        let found = unusable(&program);
        let mut wrong = Vec::new();
        for (k, (test, expected)) in QUANTIFIED.iter().enumerate() {
            let name = format!("p{k}");
            let by_backend = warned.iter().filter(|owner| **owner == name).count();
            let by_rule = found.iter().filter(|e| e.function == name).count();
            if (by_backend, by_rule) != (*expected, *expected) {
                wrong.push(format!(
                    "{test}: the backend {by_backend}, the rule {by_rule}, expected {expected}"
                ));
            }
        }
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    }

    #[test]
    fn mutated_hints_are_checked_not_trusted() {
        let lemma = ("ensures f_total(xs) >= 0", "ensures f_total(xs) > 0");
        let hinted = "(checked proof hints from demo.dfy)";
        let mutants = [
            (
                ensures_hints().replace("v_result >= 0", "v_result > 0"),
                "ensures hint 2 from demo.dfy",
                format!("a postcondition could not be proved for row 1 (line 6) {hinted}"),
            ),
            (
                ensures_hints().replace("v_n - v_i", "v_i"),
                "termination",
                format!("termination is not shown with the measure of demo.dfy {hinted}"),
            ),
            (
                call_hints().replace(lemma.0, lemma.1),
                "companion declarations verify",
                "a postcondition could not be proved on this return path".to_string(),
            ),
        ];
        for (text, blamed, reason) in mutants {
            let found = prove(&[("demo.dfy", &text)]);
            assert!(unresolved(&found), "{blamed}");
            // The blamed obligation carries its own reason, not the note about the whole
            // program.
            let hit = |e: &Evidence| e.obligation == blamed && e.detail == reason;
            assert!(found.iter().any(hit), "{blamed}: {found:?}");
        }
    }
}
