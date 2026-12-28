//! Evaluator for typed contract programs. Contracts are checked on every invocation.
//!
//! Evaluation runs on an explicit stack of suspended frames, so recursion depth is bounded
//! by the step budget and never by the native stack. A frame is one expression being
//! evaluated, one function call or one body: that of a function, or one under a chosen row.
//! Resuming a frame runs it until it either needs the value of another frame, which is then
//! pushed, or returns its own value to the frame below.
//!
//! The step budget counts resumptions: one step each time a frame starts or receives the
//! value it waited for. Refinement checks, precondition checks and postcondition checks
//! run inside the frame of the call or construction that needs them and cost no step of
//! their own. Only the expressions they evaluate do. `*`, `/` and `%` cost further steps on
//! long numbers, the length of one operand times the length of the other in all, since their
//! work grows that way and a product can double the length of a number. Lists cost further
//! steps by their length, one for every `LIST_GROUP` elements: `+` and a slice by the list
//! they build, and `==`, `!=`, `in`, `not in`, `ordered`, `multiset` and a call by the lists
//! they read, see `elements_in`. A read counts the records, variants and lists inside
//! records and variants too, each shared part as often as it occurs, since the read walks it
//! that often. So a list grown by
//! doubling ends in the step budget and not in memory, a long list cannot be read again and
//! again for one step each, and shared parts cannot make a read take exponential time. The
//! check of a value against its type costs by the lists, records and variants it enters. What
//! counts as a step is recorded behavior, because it decides which programs finish within the
//! budget.
//!
//! Diagnostics come from recorded observations. Every check (a clause, guard, example or
//! refinement predicate) owns a `Seen` map with the value of each subexpression it actually
//! evaluated. A nested call records into its own maps. A failed check is explained from
//! that map alone, so nothing is evaluated twice and a branch skipped by short circuit
//! stays unexplained. The test of an `all` or `any` is evaluated once per element, so what it
//! recorded belongs to the element tested last. The check keeps the first element that
//! decided each binder beside it.

use std::collections::{HashMap, HashSet};
use std::fmt::{self, Write};
use std::rc::Rc;

use crate::model::{
    BinaryOp, Body, Category, Clause, ClauseKind, Diagnostic, Expr, ExprKind, Failure, Function,
    Int, Limit, Multiset, Name, Pattern, PatternKind, Phase, Program, Quantifier, RecordDecl,
    RefineDecl, RowResult, Span, Stage, SumDecl, Type, TypeDecl, UnaryOp, Value, VariantDecl,
};
use crate::text;

/// Steps one top level operation may take before it is reported as unresolved.
pub const STEP_LIMIT: u64 = 100_000;

/// The list elements one further step pays for. An operation that builds or reads fewer
/// costs what it cost before lists were charged, so the step counts of programs with short
/// lists stay as recorded. It is the largest power of two for which every chain of list
/// growth that was tried ends in the step budget within 64 MB and 2 seconds: the budget then
/// pays for 1.6 million elements, which the worst chain holds in 41 MB. At 32 it holds 79 MB.
pub const LIST_GROUP: u64 = 16;

/// The nesting limit for values and types, counted in frames. Evaluation itself never nests,
/// but checking a value against the refinements inside its type costs one frame per level of
/// nesting, and so does deciding whether a declared type holds a refinement. A program that
/// needs more ends with a resource limit. The limit and the frame costs in this module
/// reproduce the depth limit of the first implementation, 5000 nested calls, so the same
/// programs are refused and recorded behavior stays the same.
const FRAME_LIMIT: u32 = 5000;
/// Frames in use when the check of a value against a type starts.
const CONFORM_FRAMES: u32 = 10;
/// Frames in use when the answer of `run` is rendered.
const DISPLAY_FRAMES: u32 = 5;

/// Names in scope with their values. The checker lets no name be in scope twice.
type Env<'p> = Vec<(&'p str, Value)>;
/// The arguments of one invocation, shared between its frame, its label and the call memo.
type Args = Rc<[Value]>;
type CallKey<'p> = (&'p str, Args);

/// Values observed while one check was evaluated, by expression node.
#[derive(Default)]
struct Seen {
    values: HashMap<*const Expr, Value>,
    /// By binder, the first element that decided it: the first one that failed the test of
    /// an `all`, or the first one that passed the test of an `any`.
    deciders: HashMap<*const Expr, Value>,
}

impl Seen {
    fn get(&self, e: &Expr) -> Option<&Value> {
        self.values.get(&std::ptr::from_ref(e))
    }

    fn insert(&mut self, e: &Expr, value: Value) {
        self.values.insert(std::ptr::from_ref(e), value);
    }
}

/// The name of a binder with the element under test. It is visible to the expressions that
/// read the scope `env`, which are the test and nothing a call from the test evaluates.
struct Binding {
    name: Name,
    value: Value,
    env: usize,
}

/// The values a binder has still to test.
enum Elements {
    /// A list and the position of its next element.
    List(Rc<[Value]>, usize),
    /// The integers from `next` up to but not including `end`.
    Range { next: Int, end: Int },
}

impl Elements {
    fn next(&mut self) -> Option<Value> {
        match self {
            Elements::List(xs, at) => {
                let value = xs.get(*at)?.clone();
                *at += 1;
                Some(value)
            }
            Elements::Range { next, end } => {
                if *next >= *end {
                    return None;
                }
                let after = next.add(&Int::from(1_i64));
                Some(Value::Int(std::mem::replace(next, after)))
            }
        }
    }
}

/// What an invocation in progress is called in a diagnostic. Arguments are kept as values
/// and rendered only when a diagnostic needs them.
enum Label<'p> {
    Call(&'p str, Args),
    Text(String),
}

impl fmt::Display for Label<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Label::Call(name, args) => write!(f, "{}", Signature(name, args)),
            Label::Text(text) => f.write_str(text),
        }
    }
}

/// A call shown as `name(arg, ...)`.
struct Signature<'a>(&'a str, &'a [Value]);

impl fmt::Display for Signature<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}(", self.0)?;
        for (i, arg) in self.1.iter().enumerate() {
            write!(f, "{}{arg}", if i > 0 { ", " } else { "" })?;
        }
        f.write_str(")")
    }
}

/// An invocation in progress and the span of the call that entered it.
struct Invocation<'p> {
    label: Label<'p>,
    site: Span,
}

/// A requires or ensures clause being evaluated right now.
struct ActiveClause<'p> {
    function: &'p str,
    kind: ClauseKind,
    number: usize,
    /// The result under test, for an ensures clause.
    result: Option<Value>,
    expr: &'p Expr,
}

/// Why evaluation stopped without a value.
enum Stop {
    /// An outer parameter refinement or precondition failed. `admitted` reports it as false.
    Inadmissible(Diagnostic),
    Failure(Failure),
}

impl From<Failure> for Stop {
    fn from(failure: Failure) -> Stop {
        Stop::Failure(failure)
    }
}

impl From<Stop> for Failure {
    fn from(stop: Stop) -> Failure {
        match stop {
            Stop::Inadmissible(diagnostic) => Failure::Fault(diagnostic),
            Stop::Failure(failure) => failure,
        }
    }
}

fn fault(category: Category, span: Span, message: impl Into<String>) -> Failure {
    Failure::fault(Phase::Run, category, span, message)
}

/// A frame was resumed in a state it cannot be in. Unreachable by construction, and reported
/// as a fault instead of a crash if a change ever breaks that.
fn stuck(span: Span) -> Stop {
    fault(
        Category::Type,
        span,
        "cannot evaluate: the evaluator lost track of a value",
    )
    .into()
}

// ---- explaining a failed check from recorded values ----

/// The bytes the answer of `run` may take. Its text can be far larger than the value, which
/// may share its parts.
const ANSWER_LIMIT: u64 = 10_000_000;

/// A value in source notation, as `run` prints its answer. A value nested deeper than the
/// frames allow is a resource limit, see `FRAME_LIMIT`, and so is one whose text takes more
/// than `ANSWER_LIMIT` bytes.
pub fn display(value: &Value) -> Result<String, Failure> {
    // Every element takes a byte at least. Counting them first keeps the walks below short.
    if elements_in(value, ANSWER_LIMIT) >= ANSWER_LIMIT
        || DISPLAY_FRAMES + display_frames(value) > FRAME_LIMIT
    {
        return Err(Failure::Resource);
    }
    value
        .text_within(usize::try_from(ANSWER_LIMIT).unwrap_or(usize::MAX))
        .ok_or(Failure::Resource)
}

/// Frames it costs to render a value: one per value, a second for an integer, and a second
/// for each record and multiset around the values inside it.
fn display_frames(value: &Value) -> u32 {
    fn deepest<'a>(values: impl Iterator<Item = &'a Value>) -> u32 {
        values.map(display_frames).max().unwrap_or(0)
    }
    match value {
        Value::Bool(_) => 1,
        Value::Int(_) => 2,
        Value::List(elements) => 1 + deepest(elements.iter()),
        Value::Variant(variant) => 1 + deepest(variant.payload.iter()),
        Value::Record(record) => 2 + deepest(record.fields.iter().map(|(_, v)| v)),
        Value::Multiset(multiset) => 2 + deepest(multiset.counts().iter().map(|(v, _)| v)),
    }
}

/// Smallest parts that made a false Boolean false: the false conjunct, both sides of a
/// false `or`, the conclusion of a false `implies`. Anything else is its own culprit.
fn culprits<'a>(e: &'a Expr, seen: &Seen, out: &mut Vec<&'a Expr>) {
    match &e.kind {
        ExprKind::Binary {
            op: BinaryOp::And,
            left,
            right,
        } => {
            let failed = if seen.get(left) == Some(&Value::Bool(true)) {
                right
            } else {
                left
            };
            culprits(failed, seen, out);
        }
        ExprKind::Binary {
            op: BinaryOp::Or,
            left,
            right,
        } => {
            culprits(left, seen, out);
            culprits(right, seen, out);
        }
        ExprKind::Binary {
            op: BinaryOp::Implies,
            right,
            ..
        } => culprits(right, seen, out),
        _ => out.push(e),
    }
}

/// What sets two unequal collections apart, or where an unordered list descends.
fn differences(e: &Expr, seen: &Seen, lines: &[&str]) -> Vec<String> {
    let vals: Vec<&Value> = e.children().filter_map(|c| seen.get(c)).collect();
    match (&e.kind, vals.as_slice()) {
        (
            ExprKind::Binary {
                op: BinaryOp::Eq, ..
            },
            [Value::Multiset(a), Value::Multiset(b)],
        ) => {
            let surplus = |x: &Multiset, y: &Multiset| {
                Multiset::from_counts(
                    x.counts()
                        .iter()
                        .map(|(v, n)| (v.clone(), n.saturating_sub(y.count(v)))),
                )
            };
            let sides = e.children().zip([surplus(a, b), surplus(b, a)]);
            sides
                .filter(|(_, only)| !only.counts().is_empty())
                .map(|(side, only)| {
                    let quoted = text::excerpt(lines, side.span);
                    format!(
                        "only in {} {only}",
                        if quoted.is_empty() {
                            "one side"
                        } else {
                            &quoted
                        }
                    )
                })
                .collect()
        }
        (
            ExprKind::Binary {
                op: BinaryOp::Eq, ..
            },
            [Value::List(a), Value::List(b)],
        ) => {
            let i = a
                .iter()
                .zip(b.iter())
                .position(|(x, y)| x != y)
                .unwrap_or(a.len().min(b.len()));
            vec![format!("first difference at index {i}")]
        }
        (ExprKind::Call { name, .. }, [Value::List(xs)]) if &**name == "ordered" => {
            let descent = xs
                .windows(2)
                .enumerate()
                .find(|(_, pair)| pair[0] > pair[1]);
            descent
                .map(|(i, pair)| format!("{} before {} at index {i}", pair[0], pair[1]))
                .into_iter()
                .collect()
        }
        _ => Vec::new(),
    }
}

/// Recorded values of the leaf's operands and of every variable it read, each once.
/// A value that reads the same as its source, such as a literal, is left out.
fn facts(leaf: &Expr, seen: &Seen, lines: &[&str], shown: &[&str]) -> Vec<String> {
    let subject = match &leaf.kind {
        ExprKind::Unary {
            op: UnaryOp::Not,
            operand,
        } => operand,
        _ => leaf,
    };
    let nodes = subject.walk();
    // The name of a binder has one value per element, so it is no fact about the check.
    let bound: Vec<&Name> = (nodes.iter())
        .filter_map(|n| match &n.kind {
            ExprKind::Quantified { name, .. } => Some(name),
            _ => None,
        })
        .collect();
    let names = (nodes.iter().copied())
        .filter(|n| matches!(&n.kind, ExprKind::Name(name) if !bound.contains(&name)));
    let mut found: Vec<(String, String)> = Vec::new();
    for node in subject.children().chain(names) {
        let Some(value) = seen.get(node) else {
            continue;
        };
        let quoted = text::excerpt(lines, node.span);
        if quoted.is_empty()
            || shown.contains(&quoted.as_str())
            || found.iter().any(|(known, _)| *known == quoted)
        {
            continue;
        }
        let value = value.to_string();
        if value != quoted {
            found.push((quoted, value));
        }
    }
    let mut out: Vec<String> = found
        .iter()
        .map(|(quoted, value)| format!("{quoted} = {value}"))
        .collect();
    out.extend(deciders(subject, seen));
    out.extend(differences(subject, seen, lines));
    out
}

/// For each binder the check evaluated once, the first element that decided it: `all(...)
/// false at x = 9`. A binder inside the test of another one ran once per element of the outer
/// one and is left out.
fn deciders(subject: &Expr, seen: &Seen) -> Vec<String> {
    let mut out = Vec::new();
    let mut pending = vec![subject];
    while let Some(e) = pending.pop() {
        let first = pending.len();
        if let ExprKind::Quantified {
            quantifier,
            name,
            domain,
            ..
        } = &e.kind
        {
            if let Some(value) = seen.deciders.get(&std::ptr::from_ref(e)) {
                let outcome = match quantifier {
                    Quantifier::All => "false",
                    Quantifier::Any => "true",
                };
                out.push(format!("{quantifier}(...) {outcome} at {name} = {value}"));
            }
            pending.extend((0..domain.parts()).filter_map(|i| domain.part(i)));
        } else {
            pending.extend(e.children());
        }
        pending[first..].reverse();
    }
    out
}

/// Why a recorded check is false: the quoted check, then each failing part with its values.
/// `shown` names values the message already states. Empty when the source is unknown.
fn explain(root: &Expr, seen: &Seen, lines: &[&str], shown: &[&str]) -> String {
    let quoted = text::excerpt(lines, root.span);
    if quoted.is_empty() {
        return String::new();
    }
    let mut leaves = Vec::new();
    culprits(root, seen, &mut leaves);
    let parts: Vec<String> = leaves
        .into_iter()
        .map(|leaf| {
            let at = if std::ptr::eq(leaf, root) {
                String::new()
            } else {
                format!(" at `{}`", text::excerpt(lines, leaf.span))
            };
            let found = facts(leaf, seen, lines, shown);
            if found.is_empty() {
                at
            } else {
                format!("{at} with {}", found.join(", "))
            }
        })
        .collect();
    format!("`{quoted}`{}", parts.join(" and"))
}

/// Matches one pattern against a value and records its bindings.
fn matches<'p>(p: &'p Pattern, v: &Value, binds: &mut Env<'p>) -> bool {
    match &p.kind {
        PatternKind::Wild => true,
        PatternKind::Bind(name) => {
            binds.push((name, v.clone()));
            true
        }
        PatternKind::Tag { name, subs } => {
            let Value::Variant(variant) = v else {
                return false;
            };
            variant.tag == *name
                && variant.payload.len() == subs.len()
                && subs
                    .iter()
                    .zip(&variant.payload)
                    .all(|(sub, x)| matches(sub, x, binds))
        }
    }
}

/// Strict binary operators. Short circuit operators are handled by the evaluator, and so are
/// `*`, `/` and `%` on integers and `+` on lists, which cost steps and can fault. The
/// evaluator also takes the steps `==`, `!=`, `in` and `not in` cost before it comes here.
fn binary(op: BinaryOp, a: &Value, b: &Value, span: Span) -> Result<Value, Failure> {
    Ok(match (op, a, b) {
        (BinaryOp::Eq, _, _) => Value::Bool(a == b),
        (BinaryOp::Ne, _, _) => Value::Bool(a != b),
        (BinaryOp::In, _, Value::List(xs)) => Value::Bool(xs.contains(a)),
        (BinaryOp::NotIn, _, Value::List(xs)) => Value::Bool(!xs.contains(a)),
        (BinaryOp::Add, Value::Int(x), Value::Int(y)) => Value::Int(x.add(y)),
        (BinaryOp::Sub, Value::Int(x), Value::Int(y)) => Value::Int(x.sub(y)),
        (BinaryOp::Lt, Value::Int(x), Value::Int(y)) => Value::Bool(x < y),
        (BinaryOp::Le, Value::Int(x), Value::Int(y)) => Value::Bool(x <= y),
        (BinaryOp::Gt, Value::Int(x), Value::Int(y)) => Value::Bool(x > y),
        (BinaryOp::Ge, Value::Int(x), Value::Int(y)) => Value::Bool(x >= y),
        _ => {
            return Err(fault(
                Category::Type,
                span,
                format!("cannot apply {op} to {a} and {b}"),
            ));
        }
    })
}

fn builtin(name: &str, vals: &[Value], span: Span) -> Result<Value, Failure> {
    Ok(match (name, vals) {
        ("len", [Value::List(xs)]) => Value::Int(Int::from(xs.len())),
        ("ordered", [Value::List(xs)]) => {
            Value::Bool(xs.windows(2).all(
                |pair| matches!((&pair[0], &pair[1]), (Value::Int(a), Value::Int(b)) if a <= b),
            ))
        }
        ("multiset", [Value::List(xs)]) => Value::Multiset(Rc::new(Multiset::of(xs))),
        ("min", [Value::Int(a), Value::Int(b)]) => Value::Int(a.min(b).clone()),
        ("max", [Value::Int(a), Value::Int(b)]) => Value::Int(a.max(b).clone()),
        _ => {
            return Err(fault(
                Category::Name,
                span,
                format!("unknown function {name}"),
            ));
        }
    })
}

/// The steps `*`, `/` or `%` costs beyond the one its frame already took: the length of one
/// operand times the length of the other in all. Numbers below 10^9 have length one, so they
/// cost nothing more. The steps are taken before the work is done, so a chain of squarings
/// ends in the step budget and not in memory.
fn long_work(a: &Int, b: &Int) -> u64 {
    let length = |n: &Int| u64::try_from(n.limbs()).unwrap_or(u64::MAX);
    length(a).saturating_mul(length(b)) - 1
}

/// What comparing or hashing `value` walks: the list elements and multiset entries inside it
/// and the records, variants and lists inside its records and variants, at every level of
/// nesting and as often as they occur, whatever the value shares. A plain field is free, so
/// a flat record costs what a number costs. A long number counts as its length, as it does
/// for `*`. Counting stops once `enough` are found, so it never walks more than the steps
/// left can pay for.
fn elements_in(value: &Value, enough: u64) -> u64 {
    fn length(part: &Value) -> u64 {
        match part {
            Value::Int(n) => u64::try_from(n.limbs()).unwrap_or(u64::MAX),
            _ => 1,
        }
    }
    fn is_plain(part: &Value) -> bool {
        match part {
            Value::Int(_) | Value::Bool(_) => true,
            Value::Variant(variant) => variant.payload.is_empty(),
            Value::List(_) | Value::Multiset(_) | Value::Record(_) => false,
        }
    }
    // Counts `parts` until `enough` are found and leaves those that hold parts to be walked.
    fn count<'a>(
        parts: impl Iterator<Item = &'a Value>,
        fields_are_free: bool,
        enough: u64,
        found: &mut u64,
        pending: &mut Vec<&'a Value>,
    ) {
        for part in parts {
            if *found >= enough {
                return;
            }
            let plain = is_plain(part);
            let cost = length(part) - u64::from(plain && fields_are_free);
            *found = found.saturating_add(cost);
            if !plain {
                pending.push(part);
            }
        }
    }
    let mut found: u64 = 0;
    // Most values read are numbers, which need no list of work.
    let mut pending = Vec::new();
    if !is_plain(value) {
        pending.push(value);
    }
    while let Some(value) = pending.pop() {
        let (found, pending) = (&mut found, &mut pending);
        match value {
            Value::Int(_) | Value::Bool(_) => {}
            Value::List(xs) => count(xs.iter(), false, enough, found, pending),
            Value::Multiset(multiset) => {
                let entries = multiset.counts().iter().map(|(x, _)| x);
                count(entries, false, enough, found, pending);
            }
            Value::Record(record) => {
                let fields = record.fields.iter().map(|(_, x)| x);
                count(fields, true, enough, found, pending);
            }
            Value::Variant(variant) => {
                count(variant.payload.iter(), true, enough, found, pending);
            }
        }
        if *found >= enough {
            break;
        }
    }
    found
}

/// What `a == b` can walk: the smaller of `elements_in` either side. The count doubles its
/// reach until one side is counted in full, so a long list beside a short one, as in
/// `xs == []`, is not walked to learn that nothing is owed.
fn elements_compared(a: &Value, b: &Value, enough: u64) -> u64 {
    let mut reach = LIST_GROUP;
    loop {
        let found = elements_in(a, reach).min(elements_in(b, reach));
        if found < reach || reach >= enough {
            return found;
        }
        reach = reach.saturating_mul(2);
    }
}

/// How an expression form is named when it cannot be evaluated.
fn kind_name(kind: &ExprKind) -> &'static str {
    match kind {
        ExprKind::Int(_) => "int",
        ExprKind::Bool(_) => "bool",
        ExprKind::Name(_) => "name",
        ExprKind::List(_) => "list",
        ExprKind::Record { .. } => "record",
        ExprKind::Variant { .. } => "variant",
        ExprKind::With { .. } => "with",
        ExprKind::Field { .. } => "field",
        ExprKind::Index { .. } => "index",
        ExprKind::Slice { .. } | ExprKind::Segment { .. } => "slice",
        ExprKind::InRange { .. } => "range",
        ExprKind::Quantified { .. } => "quantifier",
        ExprKind::Is { .. } => "variant test",
        ExprKind::Call { .. } => "call",
        ExprKind::Unary { .. } => "unary",
        ExprKind::Binary { .. } => "binary",
    }
}

// ---- the machine ----

/// What resuming a frame or a check inside it leads to: a frame whose value is needed
/// first, or the finished outcome.
enum Poll<'p, 'e, T> {
    Push(Frame<'p, 'e>),
    Ready(T),
}

/// One suspended unit of work on the evaluation stack. `'e` is the lifetime of the
/// expression under evaluation, which is shorter than the program's for a host argument.
enum Frame<'p, 'e> {
    Eval(Eval<'p, 'e>),
    Call(Call<'p>),
    Body(BodyRun<'p>),
}

impl<'p: 'e, 'e> Frame<'p, 'e> {
    fn resume(
        &mut self,
        rt: &mut Runtime<'p>,
        sent: Option<Value>,
    ) -> Result<Poll<'p, 'e, Value>, Stop> {
        match self {
            Frame::Eval(frame) => frame.resume(rt, sent),
            Frame::Call(frame) => Ok(frame.resume(rt, sent)?),
            Frame::Body(frame) => Ok(frame.resume(rt, sent)?),
        }
    }
}

/// Deep check of one value against the refinements inside one type. Finishes with the
/// first violated refinement, the predicate part that failed and the offending value, or
/// with nothing when the value conforms. Lives inside the frame that needs the answer.
struct Conform<'p> {
    /// Work still to do, next task last.
    tasks: Vec<ConformTask<'p>>,
    /// The refinement whose predicate is being evaluated.
    waiting: Option<&'p RefineDecl>,
    /// Lists, records and variants entered so far. Every `LIST_GROUP` of them cost a step,
    /// since shared parts are entered as often as they occur and may hold no predicate.
    entered: u64,
}

enum ConformTask<'p> {
    /// Check the value against everything inside the type. The number is the frames in use
    /// at this level of nesting, see `FRAME_LIMIT`.
    Visit(Value, Type, u32),
    /// Check the elements of a list from the given position on against the element type, each
    /// at the given count of frames. One element is taken at a time, so a long list is never
    /// laid out as tasks.
    Elements(Rc<[Value]>, usize, Rc<Type>, u32),
    /// Evaluate the predicate of a refinement whose base the value already conforms to.
    Predicate(&'p RefineDecl, Value),
}

impl<'p> Conform<'p> {
    fn new(value: Value, ty: Type) -> Conform<'p> {
        Conform {
            tasks: vec![ConformTask::Visit(value, ty, CONFORM_FRAMES)],
            waiting: None,
            entered: 0,
        }
    }

    /// A check of `value` against `ty`, or nothing when the type holds no refinement.
    fn start(
        rt: &mut Runtime<'p>,
        value: &Value,
        ty: &Type,
    ) -> Result<Option<Conform<'p>>, Failure> {
        Ok(rt
            .refined(ty)?
            .then(|| Conform::new(value.clone(), ty.clone())))
    }

    fn resume(
        &mut self,
        rt: &mut Runtime<'p>,
        sent: Option<Value>,
    ) -> Result<Poll<'p, 'p, Option<String>>, Failure> {
        if let Some((refine, value)) = self.waiting.take().zip(sent) {
            let (ok, seen) = rt.end_check(&refine.pred, value, false);
            rt.envs.pop();
            if !ok {
                let why = explain(&refine.pred, &seen, &rt.lines, &[]);
                let bad = if why.is_empty() {
                    refine.name.to_string()
                } else {
                    format!("{} where {why}", refine.name)
                };
                return Ok(Poll::Ready(Some(bad)));
            }
        }
        while let Some(task) = self.tasks.pop() {
            let (value, ty, frames) = match task {
                ConformTask::Visit(value, ty, frames) => (value, ty, frames),
                ConformTask::Elements(xs, at, elem, frames) => {
                    let Some(x) = xs.get(at).cloned() else {
                        continue;
                    };
                    let ty = (*elem).clone();
                    self.tasks
                        .push(ConformTask::Elements(xs, at + 1, elem, frames));
                    (x, ty, frames)
                }
                ConformTask::Predicate(refine, value) => {
                    rt.envs.push(vec![("self", value)]);
                    self.waiting = Some(refine);
                    return Ok(Poll::Push(rt.begin_check(
                        &refine.pred,
                        rt.envs.len() - 1,
                        None,
                    )));
                }
            };
            if !rt.refined_at(&ty, frames + 1)? {
                continue;
            }
            if !matches!(value, Value::Int(_) | Value::Bool(_)) {
                self.entered += 1;
                if self.entered.is_multiple_of(LIST_GROUP) {
                    rt.spend(1)?;
                }
            }
            match &ty {
                Type::Named(name) => match rt.types.get(&**name).copied() {
                    Some(TypeDecl::Refine(refine)) => {
                        self.tasks
                            .push(ConformTask::Predicate(refine, value.clone()));
                        self.tasks
                            .push(ConformTask::Visit(value, refine.base.clone(), frames + 1));
                    }
                    Some(TypeDecl::Record(decl)) => {
                        let Value::Record(record) = &value else {
                            continue;
                        };
                        let parts = decl.fields.iter().zip(&record.fields).rev();
                        self.tasks.extend(parts.map(|(f, (_, x))| {
                            ConformTask::Visit(x.clone(), f.ty.clone(), frames + 1)
                        }));
                    }
                    Some(TypeDecl::Sum(decl)) => {
                        let Value::Variant(variant) = &value else {
                            continue;
                        };
                        let Some(known) = decl.variants.iter().find(|v| v.name == variant.tag)
                        else {
                            continue;
                        };
                        let parts = known.payload.iter().zip(&variant.payload).rev();
                        self.tasks
                            .extend(parts.map(|(t, x)| {
                                ConformTask::Visit(x.clone(), t.clone(), frames + 1)
                            }));
                    }
                    None => {}
                },
                Type::List(elem) => {
                    let Value::List(xs) = &value else { continue };
                    let rest = ConformTask::Elements(xs.clone(), 0, elem.clone(), frames + 1);
                    self.tasks.push(rest);
                }
                Type::Int | Type::Bool | Type::Multiset(_) | Type::Applied(..) => {}
            }
        }
        Ok(Poll::Ready(None))
    }
}

/// Check of parameter types and preconditions for one invocation. Finishes with the index
/// of the parameter scope. Lives inside the call frame, or runs alone for `admitted`.
struct Admit<'p> {
    func: &'p Function,
    args: Args,
    /// An outer failure is the caller's, and `admitted` answers it with false.
    outer: bool,
    stage: AdmitStage<'p>,
}

enum AdmitStage<'p> {
    /// Checking parameters in order. `next` is the first one not started.
    Params {
        next: usize,
        conform: Option<Conform<'p>>,
    },
    /// Checking requires clauses in order. `next` indexes the clause list.
    Requires {
        scope: usize,
        next: usize,
        number: usize,
        waiting: Option<&'p Clause>,
    },
}

impl<'p> Admit<'p> {
    fn new(func: &'p Function, args: Args, outer: bool) -> Admit<'p> {
        Admit {
            func,
            args,
            outer,
            stage: AdmitStage::Params {
                next: 0,
                conform: None,
            },
        }
    }

    fn resume(
        &mut self,
        rt: &mut Runtime<'p>,
        mut sent: Option<Value>,
    ) -> Result<Poll<'p, 'p, usize>, Stop> {
        let func = self.func;
        let outer = self.outer;
        let reject = |diagnostic| {
            if outer {
                Stop::Inadmissible(diagnostic)
            } else {
                Stop::Failure(Failure::Fault(diagnostic))
            }
        };
        loop {
            match &mut self.stage {
                AdmitStage::Params { next, conform } => {
                    if let Some(check) = conform {
                        match check.resume(rt, sent.take())? {
                            Poll::Push(frame) => return Ok(Poll::Push(frame)),
                            Poll::Ready(None) => *conform = None,
                            Poll::Ready(Some(bad)) => {
                                let (p, a) = (&func.params[*next - 1], &self.args[*next - 1]);
                                let what = format!("argument {} = {a} violates {bad}", p.name);
                                return Err(reject(rt.diag(Category::Refinement, p.span, &what)));
                            }
                        }
                    }
                    match (func.params.get(*next), self.args.get(*next)) {
                        (Some(p), Some(a)) => {
                            *conform = Conform::start(rt, a, &p.ty)?;
                            *next += 1;
                        }
                        _ => {
                            rt.envs.push(
                                func.params
                                    .iter()
                                    .map(|p| &*p.name)
                                    .zip(self.args.iter().cloned())
                                    .collect(),
                            );
                            let scope = rt.envs.len() - 1;
                            self.stage = AdmitStage::Requires {
                                scope,
                                next: 0,
                                number: 0,
                                waiting: None,
                            };
                        }
                    }
                }
                AdmitStage::Requires {
                    scope,
                    next,
                    number,
                    waiting,
                } => {
                    if let Some((clause, value)) = waiting.take().zip(sent.take()) {
                        let (ok, seen) = rt.end_check(&clause.expr, value, true);
                        if !ok {
                            let what = format!(
                                "requires clause {number} failed{}",
                                rt.why(&clause.expr, &seen, &[])
                            );
                            return Err(reject(rt.diag(Category::Requires, clause.span, &what)));
                        }
                    }
                    let mut rest = func.clauses.iter().enumerate().skip(*next);
                    let Some((at, clause)) = rest.find(|(_, c)| c.kind == ClauseKind::Requires)
                    else {
                        return Ok(Poll::Ready(*scope));
                    };
                    (*next, *number, *waiting) = (at + 1, *number + 1, Some(clause));
                    let active = ActiveClause {
                        function: &func.name,
                        kind: ClauseKind::Requires,
                        number: *number,
                        result: None,
                        expr: &clause.expr,
                    };
                    return Ok(Poll::Push(rt.begin_check(
                        &clause.expr,
                        *scope,
                        Some(active),
                    )));
                }
            }
        }
    }
}

/// One function invocation with full contract checking.
struct Call<'p> {
    func: &'p Function,
    args: Args,
    /// Span of the call expression that entered it.
    site: Span,
    stage: CallStage<'p>,
}

enum CallStage<'p> {
    Start {
        outer: bool,
    },
    Admit(Admit<'p>),
    /// Waiting for the body's value.
    Body {
        scope: usize,
    },
    /// Checking the result against the return type.
    Result {
        scope: usize,
        result: Value,
        conform: Conform<'p>,
    },
    /// Checking ensures clauses in order. `next` indexes the clause list.
    Ensures {
        scope: usize,
        result: Value,
        next: usize,
        number: usize,
        waiting: Option<&'p Clause>,
    },
}

impl<'p> Call<'p> {
    fn new(func: &'p Function, args: Args, outer: bool, site: Span) -> Call<'p> {
        Call {
            func,
            args,
            site,
            stage: CallStage::Start { outer },
        }
    }

    fn resume(
        &mut self,
        rt: &mut Runtime<'p>,
        mut sent: Option<Value>,
    ) -> Result<Poll<'p, 'p, Value>, Stop> {
        let func = self.func;
        loop {
            match &mut self.stage {
                CallStage::Start { outer } => {
                    // The arguments are hashed and compared to look the call up.
                    for arg in self.args.iter() {
                        rt.spend_read(arg)?;
                    }
                    let key: CallKey = (&*func.name, self.args.clone());
                    if let Some(known) = rt.calls.get(&key) {
                        return Ok(Poll::Ready(known.clone()));
                    }
                    if rt.active.contains(&key) {
                        let what = format!(
                            "calls {} again while that call is still active",
                            Signature(&func.name, &self.args)
                        );
                        return Err(
                            Failure::Fault(rt.diag(Category::Cycle, func.span, &what)).into()
                        );
                    }
                    rt.active.insert(key);
                    rt.frames.push(Invocation {
                        label: Label::Call(&func.name, self.args.clone()),
                        site: self.site,
                    });
                    rt.current = Some(func);
                    self.stage = CallStage::Admit(Admit::new(func, self.args.clone(), *outer));
                }
                CallStage::Admit(admit) => match admit.resume(rt, sent.take())? {
                    Poll::Push(frame) => return Ok(Poll::Push(frame)),
                    Poll::Ready(scope) => {
                        self.stage = CallStage::Body { scope };
                        return Ok(Poll::Push(Frame::Body(BodyRun {
                            func,
                            body: &func.body,
                            under: None,
                            scope,
                            stage: BodyStage::Start,
                        })));
                    }
                },
                CallStage::Body { scope } => {
                    let Some(result) = sent.take() else {
                        return Err(stuck(func.span));
                    };
                    let scope = *scope;
                    self.stage = match Conform::start(rt, &result, &func.ret)? {
                        Some(conform) => CallStage::Result {
                            scope,
                            result,
                            conform,
                        },
                        None => rt.ensuring(scope, result),
                    };
                }
                CallStage::Result {
                    scope,
                    result,
                    conform,
                } => match conform.resume(rt, sent.take())? {
                    Poll::Push(frame) => return Ok(Poll::Push(frame)),
                    Poll::Ready(None) => self.stage = rt.ensuring(*scope, result.clone()),
                    Poll::Ready(Some(bad)) => {
                        let what = format!("result {result} violates {bad}");
                        return Err(
                            Failure::Fault(rt.diag(Category::Post, func.span, &what)).into()
                        );
                    }
                },
                CallStage::Ensures {
                    scope,
                    result,
                    next,
                    number,
                    waiting,
                } => {
                    if let Some((clause, value)) = waiting.take().zip(sent.take()) {
                        let (ok, seen) = rt.end_check(&clause.expr, value, true);
                        if !ok {
                            let why = rt.why(&clause.expr, &seen, &["result"]);
                            let what =
                                format!("ensures clause {number} failed for result {result}{why}");
                            return Err(Failure::Fault(rt.diag(
                                Category::Post,
                                clause.span,
                                &what,
                            ))
                            .into());
                        }
                    }
                    let mut rest = func.clauses.iter().enumerate().skip(*next);
                    let Some((at, clause)) = rest.find(|(_, c)| c.kind == ClauseKind::Ensures)
                    else {
                        let key: CallKey = (&*func.name, self.args.clone());
                        rt.active.remove(&key);
                        rt.frames.pop();
                        rt.envs.truncate(*scope);
                        rt.calls.insert(key, result.clone());
                        return Ok(Poll::Ready(result.clone()));
                    };
                    (*next, *number, *waiting) = (at + 1, *number + 1, Some(clause));
                    let active = ActiveClause {
                        function: &func.name,
                        kind: ClauseKind::Ensures,
                        number: *number,
                        result: Some(result.clone()),
                        expr: &clause.expr,
                    };
                    return Ok(Poll::Push(rt.begin_check(
                        &clause.expr,
                        *scope,
                        Some(active),
                    )));
                }
            }
        }
    }
}

/// Selection of exactly one row of a body, then the evaluation of only that row's result. A
/// gap or an overlap is reported with the rows involved and the values they saw. The guards
/// and subjects of a function's body see the original arguments. A body under a row is
/// started only when that row is chosen, so its guards and subjects may rely on it.
struct BodyRun<'p> {
    func: &'p Function,
    /// The body of the function, or a body under one of the rows chosen so far.
    body: &'p Body,
    /// The line of the body when it stands under a row. A gap in it is reported with it.
    under: Option<u32>,
    /// Index of the scope the guards and subjects read names from.
    scope: usize,
    stage: BodyStage,
}

enum BodyStage {
    Start,
    /// Evaluating every guard in order. `next` is the first row not started. Rows are
    /// numbered from 1 within their body.
    Guards {
        next: usize,
        hits: Vec<usize>,
        misses: Vec<(usize, Seen)>,
    },
    /// Evaluating the subjects of a match in order. `seen` indexes their shared record.
    Subjects {
        seen: usize,
        values: Vec<Value>,
    },
    /// Waiting for the value of the chosen row, an expression.
    Result,
    /// Waiting for the value of the body under the chosen row.
    Under,
}

impl<'p> BodyRun<'p> {
    fn resume(
        &mut self,
        rt: &mut Runtime<'p>,
        sent: Option<Value>,
    ) -> Result<Poll<'p, 'p, Value>, Stop> {
        let (func, body, scope, under) = (self.func, self.body, self.scope, self.under);
        if matches!(self.stage, BodyStage::Start) {
            self.stage = match body {
                Body::When(_) => BodyStage::Guards {
                    next: 0,
                    hits: Vec::new(),
                    misses: Vec::new(),
                },
                Body::Match { .. } => {
                    rt.seens.push(Seen::default());
                    BodyStage::Subjects {
                        seen: rt.seens.len() - 1,
                        values: Vec::new(),
                    }
                }
            };
        }
        // Where a gap is, for a body under a row.
        let place = || match under {
            Some(line) => format!(" in the body at line {line}"),
            None => String::new(),
        };
        let (result, env) = match (&mut self.stage, body) {
            (BodyStage::Guards { next, hits, misses }, Body::When(rows)) => {
                if let Some((row, value)) = next.checked_sub(1).and_then(|i| rows.get(i)).zip(sent)
                {
                    let (ok, seen) = rt.end_check(&row.guard, value, false);
                    if ok {
                        hits.push(*next)
                    } else {
                        misses.push((*next, seen))
                    }
                }
                if let Some(row) = rows.get(*next) {
                    *next += 1;
                    return Ok(Poll::Push(rt.begin_check(&row.guard, scope, None)));
                }
                match hits.as_slice() {
                    [hit] => {
                        rt.chose(rows[*hit - 1].span);
                        (&rows[*hit - 1].result, scope)
                    }
                    [] => {
                        let why = misses.iter().map(|(i, seen)| {
                            format!(", row {i}{}", rt.why(&rows[*i - 1].guard, seen, &[]))
                        });
                        let what = format!("no row matches{}{}", place(), why.collect::<String>());
                        return Err(Failure::Fault(rt.diag(
                            Category::Definition,
                            func.span,
                            &what,
                        ))
                        .into());
                    }
                    many => {
                        let places = many
                            .iter()
                            .map(|i| format!("row {i} at line {}", rows[*i - 1].span.line));
                        return Err(rt.overlap(func, &places.collect::<Vec<_>>()));
                    }
                }
            }
            (BodyStage::Subjects { seen, values }, Body::Match { subjects, rows }) => {
                if let Some((subject, value)) = subjects.get(values.len()).zip(sent) {
                    rt.observe(*seen, subject, &value);
                    values.push(value);
                }
                if let Some(subject) = subjects.get(values.len()) {
                    return Ok(Poll::Push(Frame::Eval(Eval::new(subject, scope, *seen))));
                }
                let mut hits = Vec::new();
                for (i, row) in rows.iter().enumerate() {
                    let mut binds = Env::new();
                    if row
                        .patterns
                        .iter()
                        .zip(values.iter())
                        .all(|(p, v)| matches(p, v, &mut binds))
                    {
                        hits.push((i + 1, row, binds));
                    }
                }
                let observed = rt.seens.pop().unwrap_or_default();
                if hits.len() > 1 {
                    let places = hits
                        .iter()
                        .map(|(i, row, _)| format!("row {i} at line {}", row.span.line));
                    return Err(rt.overlap(func, &places.collect::<Vec<_>>()));
                }
                let Some((_, row, mut binds)) = hits.pop() else {
                    let shown = subjects.iter().map(|s| {
                        let quoted = text::excerpt(&rt.lines, s.span);
                        let value = observed.get(s).map(Value::to_string).unwrap_or_default();
                        if quoted.is_empty() || quoted == value {
                            value
                        } else {
                            format!("{quoted} = {value}")
                        }
                    });
                    let what = format!(
                        "no row matches{}, subjects {}",
                        place(),
                        shown.collect::<Vec<_>>().join(", ")
                    );
                    return Err(
                        Failure::Fault(rt.diag(Category::Definition, func.span, &what)).into(),
                    );
                };
                rt.chose(row.span);
                let mut inner = rt.envs.get(scope).cloned().unwrap_or_default();
                inner.append(&mut binds);
                rt.envs.push(inner);
                (&row.result, rt.envs.len() - 1)
            }
            (BodyStage::Result | BodyStage::Under, _) => {
                let Some(value) = sent else {
                    return Err(stuck(func.span));
                };
                // Only an expression recorded what it saw.
                if matches!(self.stage, BodyStage::Result) {
                    rt.seens.pop();
                }
                rt.envs.truncate(scope + 1);
                return Ok(Poll::Ready(value));
            }
            (BodyStage::Start | BodyStage::Guards { .. } | BodyStage::Subjects { .. }, _) => {
                return Err(stuck(func.span));
            }
        };
        match result {
            RowResult::Expr(result) => {
                self.stage = BodyStage::Result;
                rt.seens.push(Seen::default());
                Ok(Poll::Push(Frame::Eval(Eval::new(
                    result,
                    env,
                    rt.seens.len() - 1,
                ))))
            }
            RowResult::Body { line, body } => {
                self.stage = BodyStage::Under;
                Ok(Poll::Push(Frame::Body(BodyRun {
                    func,
                    body,
                    under: Some(*line),
                    scope: env,
                    stage: BodyStage::Start,
                })))
            }
        }
    }
}

/// Evaluation of one expression: its operands in order, then the node itself.
struct Eval<'p, 'e> {
    expr: &'e Expr,
    /// Index of the scope the expression reads names from.
    env: usize,
    /// Index of the record that receives the value of every operand actually evaluated.
    seen: usize,
    vals: Vec<Value>,
    stage: EvalStage<'p>,
}

enum EvalStage<'p> {
    Operands,
    /// Checking the parts of a record or variant under construction.
    Building(Build<'p>),
    /// Waiting for the value of a called function.
    Calling,
    /// Evaluating the test of a binder for one element after another.
    Testing {
        /// The elements not yet tested.
        rest: Elements,
        /// Whether an element settled the answer: one that fails for `all`, one that passes
        /// for `any`.
        decided: bool,
    },
}

/// A record or variant whose parts are checked against their declared types before it exists.
struct Build<'p> {
    shape: Shape<'p>,
    /// The parts in declaration order.
    parts: Vec<Value>,
    /// The first part not started.
    next: usize,
    conform: Option<Conform<'p>>,
}

#[derive(Clone, Copy)]
enum Shape<'p> {
    Record(&'p RecordDecl),
    Variant(&'p SumDecl, &'p VariantDecl),
}

impl<'p> Build<'p> {
    fn new(shape: Shape<'p>, parts: Vec<Value>) -> Build<'p> {
        Build {
            shape,
            parts,
            next: 0,
            conform: None,
        }
    }

    fn part_type(&self, i: usize) -> Option<&'p Type> {
        match self.shape {
            Shape::Record(decl) => decl.fields.get(i).map(|f| &f.ty),
            Shape::Variant(_, variant) => variant.payload.get(i),
        }
    }

    fn resume(
        &mut self,
        rt: &mut Runtime<'p>,
        mut sent: Option<Value>,
        span: Span,
    ) -> Result<Poll<'p, 'p, Value>, Stop> {
        loop {
            if let Some(check) = &mut self.conform {
                match check.resume(rt, sent.take())? {
                    Poll::Push(frame) => return Ok(Poll::Push(frame)),
                    Poll::Ready(None) => self.conform = None,
                    Poll::Ready(Some(bad)) => {
                        let part = &self.parts[self.next - 1];
                        let what = match self.shape {
                            Shape::Record(decl) => {
                                format!(
                                    "{}.{} = {part} violates {bad}",
                                    decl.name,
                                    decl.fields[self.next - 1].name
                                )
                            }
                            Shape::Variant(_, variant) => {
                                format!("{} payload {part} violates {bad}", variant.name)
                            }
                        };
                        return Err(
                            Failure::Fault(rt.diag(Category::Refinement, span, &what)).into()
                        );
                    }
                }
            }
            let Some((ty, part)) = self.part_type(self.next).zip(self.parts.get(self.next)) else {
                let parts = std::mem::take(&mut self.parts);
                return Ok(Poll::Ready(match self.shape {
                    Shape::Record(decl) => Value::record(
                        decl.name.clone(),
                        decl.fields
                            .iter()
                            .map(|f| f.name.clone())
                            .zip(parts)
                            .collect(),
                    ),
                    Shape::Variant(sum, variant) => {
                        Value::variant(sum.name.clone(), variant.name.clone(), parts)
                    }
                }));
            };
            self.conform = Conform::start(rt, part, ty)?;
            self.next += 1;
        }
    }
}

impl<'p: 'e, 'e> Eval<'p, 'e> {
    fn new(expr: &'e Expr, env: usize, seen: usize) -> Eval<'p, 'e> {
        Eval {
            expr,
            env,
            seen,
            vals: Vec::new(),
            stage: EvalStage::Operands,
        }
    }

    fn resume(
        &mut self,
        rt: &mut Runtime<'p>,
        sent: Option<Value>,
    ) -> Result<Poll<'p, 'e, Value>, Stop> {
        let e = self.expr;
        match &mut self.stage {
            EvalStage::Operands => {}
            EvalStage::Building(build) => return build.resume(rt, sent, e.span),
            EvalStage::Calling => return sent.map(Poll::Ready).ok_or_else(|| stuck(e.span)),
            EvalStage::Testing { .. } => return self.test(rt, sent),
        }
        if let Some(value) = sent {
            if let Some(operand) = self.operand(self.vals.len()) {
                rt.observe(self.seen, operand, &value);
            }
            // `item in low..high` says `low <= item and item < high`, so an item below the
            // range decides alone.
            if let ExprKind::InRange { negated, .. } = &e.kind
                && let ([Value::Int(item)], Value::Int(low)) = (self.vals.as_slice(), &value)
                && item < low
            {
                return Ok(Poll::Ready(Value::Bool(*negated)));
            }
            if let ExprKind::Binary { op, .. } = &e.kind
                && op.is_lazy()
            {
                // The left side decides alone when it settles the answer. Otherwise the right side
                // is the answer.
                if !self.vals.is_empty() {
                    return Ok(Poll::Ready(value));
                }
                if (*op == BinaryOp::Or) == value.truthy() {
                    return Ok(Poll::Ready(Value::Bool(*op != BinaryOp::And)));
                }
            }
            self.vals.push(value);
        }
        if let Some(operand) = self.operand(self.vals.len()) {
            return Ok(Poll::Push(Frame::Eval(Eval::new(
                operand, self.env, self.seen,
            ))));
        }
        self.finish(rt)
    }

    /// The `i`-th operand evaluated before the node itself. The test of a binder is none,
    /// since it is evaluated once per element.
    fn operand(&self, i: usize) -> Option<&'e Expr> {
        match &self.expr.kind {
            ExprKind::Quantified { domain, .. } => domain.part(i),
            _ => self.expr.child(i),
        }
    }

    /// Where a read out of range or a division by a divisor that is not positive happened:
    /// the quoted expression with the values it saw. Host arguments are parsed apart from the
    /// program, so only program code is quoted.
    fn place(&self, rt: &Runtime<'p>) -> String {
        let quoted = match (rt.frames.is_empty(), rt.seens.get(self.seen)) {
            (false, Some(seen)) => explain(self.expr, seen, &rt.lines, &[]),
            (true, _) | (false, None) => String::new(),
        };
        if quoted.is_empty() {
            quoted
        } else {
            format!(" at {quoted}")
        }
    }

    /// Tests the elements of a binder one after another. Every element is tested, also after
    /// the answer is known, so the answer and the faults do not depend on their order.
    fn test(
        &mut self,
        rt: &mut Runtime<'p>,
        sent: Option<Value>,
    ) -> Result<Poll<'p, 'e, Value>, Stop> {
        let e = self.expr;
        let (
            ExprKind::Quantified {
                quantifier,
                name,
                test,
                ..
            },
            EvalStage::Testing { rest, decided },
        ) = (&e.kind, &mut self.stage)
        else {
            return Err(stuck(e.span));
        };
        let any = *quantifier == Quantifier::Any;
        if let Some(value) = sent {
            let Some(tested) = rt.binders.pop() else {
                return Err(stuck(e.span));
            };
            if value.truthy() == any && !*decided {
                *decided = true;
                if let Some(seen) = rt.seens.get_mut(self.seen) {
                    seen.deciders.insert(std::ptr::from_ref(e), tested.value);
                }
            }
        }
        let Some(value) = rest.next() else {
            return Ok(Poll::Ready(Value::Bool(*decided == any)));
        };
        rt.binders.push(Binding {
            name: name.clone(),
            value,
            env: self.env,
        });
        Ok(Poll::Push(Frame::Eval(Eval::new(
            test, self.env, self.seen,
        ))))
    }

    /// Computes the node from the values of its operands.
    fn finish(&mut self, rt: &mut Runtime<'p>) -> Result<Poll<'p, 'e, Value>, Stop> {
        let e = self.expr;
        let vals = std::mem::take(&mut self.vals);
        let cannot = || {
            Stop::Failure(fault(
                Category::Type,
                e.span,
                format!("cannot evaluate {}", kind_name(&e.kind)),
            ))
        };
        let mut build = match &e.kind {
            ExprKind::Int(n) => return Ok(Poll::Ready(Value::Int(n.clone()))),
            ExprKind::Bool(flag) => return Ok(Poll::Ready(Value::Bool(*flag))),
            ExprKind::Name(name) => {
                let binder = (rt.binders.iter().rev())
                    .find(|binding| binding.env == self.env && binding.name == *name)
                    .map(|binding| &binding.value);
                let scoped = || {
                    let env = rt.envs.get(self.env)?;
                    let found = env.iter().rev().find(|(known, _)| *known == &**name);
                    found.map(|(_, value)| value)
                };
                if let Some(value) = binder.or_else(scoped) {
                    return Ok(Poll::Ready(value.clone()));
                }
                let Some((sum, variant)) = rt.ctors.get(&**name).copied() else {
                    return Err(
                        fault(Category::Name, e.span, format!("unbound name {name}")).into(),
                    );
                };
                Build::new(Shape::Variant(sum, variant), Vec::new())
            }
            ExprKind::List(_) => return Ok(Poll::Ready(Value::list(vals))),
            ExprKind::Record { name, fields } => {
                let Some(TypeDecl::Record(decl)) = rt.types.get(&**name).copied() else {
                    return Err(cannot());
                };
                let given = |wanted: &str| {
                    fields
                        .iter()
                        .position(|(field, _)| &**field == wanted)
                        .and_then(|i| vals.get(i))
                };
                let parts: Option<Vec<Value>> = decl
                    .fields
                    .iter()
                    .map(|f| given(&f.name).cloned())
                    .collect();
                Build::new(Shape::Record(decl), parts.ok_or_else(cannot)?)
            }
            ExprKind::Variant { name, .. } => {
                let Some((sum, variant)) = rt.ctors.get(&**name).copied() else {
                    return Err(cannot());
                };
                Build::new(Shape::Variant(sum, variant), vals)
            }
            ExprKind::With { field, .. } => {
                let [Value::Record(base), new] = vals.as_slice() else {
                    return Err(cannot());
                };
                let Some(TypeDecl::Record(decl)) = rt.types.get(&*base.type_name).copied() else {
                    return Err(cannot());
                };
                let given = |wanted: &str| match wanted == &**field {
                    true => Some(new),
                    false => base
                        .fields
                        .iter()
                        .find(|(known, _)| &**known == wanted)
                        .map(|(_, value)| value),
                };
                let parts: Option<Vec<Value>> = decl
                    .fields
                    .iter()
                    .map(|f| given(&f.name).cloned())
                    .collect();
                Build::new(Shape::Record(decl), parts.ok_or_else(cannot)?)
            }
            ExprKind::Field { field, .. } => {
                let [Value::Record(base)] = vals.as_slice() else {
                    return Err(cannot());
                };
                let value = base
                    .fields
                    .iter()
                    .find(|(known, _)| known == field)
                    .map(|(_, value)| value.clone());
                return value.map(Poll::Ready).ok_or_else(cannot);
            }
            ExprKind::Index { .. } | ExprKind::Slice { .. } => {
                let [Value::List(xs), Value::Int(i)] = vals.as_slice() else {
                    return Err(cannot());
                };
                let slicing = matches!(e.kind, ExprKind::Slice { .. });
                let Some(at) = i
                    .to_usize()
                    .filter(|at| *at < xs.len() + usize::from(slicing))
                else {
                    let what = format!(
                        "index {i} is out of range for a list of length {}{}",
                        xs.len(),
                        self.place(rt)
                    );
                    return Err(Failure::Fault(rt.diag(Category::Bounds, e.span, &what)).into());
                };
                if !slicing {
                    return Ok(Poll::Ready(xs[at].clone()));
                }
                let rest = &xs[at..];
                return Ok(Poll::Ready(rt.build(rest.len(), rest.iter().cloned())?));
            }
            ExprKind::Segment { start, .. } => {
                let zero = Int::from(0_i64);
                let (xs, from, to) = match (start, vals.as_slice()) {
                    (Some(_), [Value::List(xs), Value::Int(from), Value::Int(to)]) => {
                        (xs, from, to)
                    }
                    (None, [Value::List(xs), Value::Int(to)]) => (xs, &zero, to),
                    _ => return Err(cannot()),
                };
                let ends = from.to_usize().zip(to.to_usize());
                let Some((at, end)) = ends.filter(|(at, end)| at <= end && *end <= xs.len()) else {
                    let what = format!(
                        "slice {from}:{to} is out of range for a list of length {}{}",
                        xs.len(),
                        self.place(rt)
                    );
                    return Err(Failure::Fault(rt.diag(Category::Bounds, e.span, &what)).into());
                };
                let part = &xs[at..end];
                return Ok(Poll::Ready(rt.build(part.len(), part.iter().cloned())?));
            }
            ExprKind::InRange { negated, .. } => {
                let [Value::Int(item), Value::Int(low), Value::Int(high)] = vals.as_slice() else {
                    return Err(cannot());
                };
                let inside = low <= item && item < high;
                return Ok(Poll::Ready(Value::Bool(inside != *negated)));
            }
            ExprKind::Quantified { .. } => {
                let rest = match vals.as_slice() {
                    [Value::List(xs)] => Elements::List(xs.clone(), 0),
                    [Value::Int(low), Value::Int(high)] => Elements::Range {
                        next: low.clone(),
                        end: high.clone(),
                    },
                    _ => return Err(cannot()),
                };
                self.stage = EvalStage::Testing {
                    rest,
                    decided: false,
                };
                return self.test(rt, None);
            }
            ExprKind::Is {
                pattern, negated, ..
            } => {
                let [value] = vals.as_slice() else {
                    return Err(cannot());
                };
                // The checker left no name in the pattern, so nothing is bound.
                let fits = matches(pattern, value, &mut Env::new());
                return Ok(Poll::Ready(Value::Bool(fits != *negated)));
            }
            ExprKind::Call { name, .. } => {
                let Some(func) = rt.functions.get(&**name).copied() else {
                    // `len` reads no element, and `min` and `max` take no list.
                    if let ("ordered" | "multiset", [xs]) = (&**name, vals.as_slice()) {
                        rt.spend_read(xs)?;
                    }
                    return Ok(Poll::Ready(builtin(name, &vals, e.span)?));
                };
                self.stage = EvalStage::Calling;
                return Ok(Poll::Push(Frame::Call(Call::new(
                    func,
                    vals.into(),
                    false,
                    e.span,
                ))));
            }
            ExprKind::Unary { op, .. } => {
                return match (op, vals.as_slice()) {
                    (UnaryOp::Not, [value]) => Ok(Poll::Ready(Value::Bool(!value.truthy()))),
                    (UnaryOp::Neg, [Value::Int(n)]) => Ok(Poll::Ready(Value::Int(n.neg()))),
                    (UnaryOp::Not | UnaryOp::Neg, _) => Err(cannot()),
                };
            }
            ExprKind::Binary { op, .. } => {
                let [a, b] = vals.as_slice() else {
                    return Err(cannot());
                };
                let value = match (op, a, b) {
                    (BinaryOp::Mul, Value::Int(x), Value::Int(y)) => {
                        rt.spend(long_work(x, y))?;
                        Value::Int(x.mul(y))
                    }
                    (BinaryOp::Div | BinaryOp::Mod, Value::Int(x), Value::Int(y)) => {
                        // A divisor that is not positive has no answer, as an index out of
                        // range has none.
                        let Some(divisor) = y.positive() else {
                            let what = format!("divisor {y} is not positive{}", self.place(rt));
                            let diagnostic = rt.diag(Category::Bounds, e.span, &what);
                            return Err(Failure::Fault(diagnostic).into());
                        };
                        rt.spend(long_work(x, y))?;
                        // A defect of the division is no answer and no fault of the program.
                        let (quotient, remainder) = x.div_rem(divisor).map_err(|_| {
                            Failure::Limit(Limit {
                                stage: Stage::Execution,
                                span: e.span,
                                message: "internal fault: long division failed its own check"
                                    .to_string(),
                            })
                        })?;
                        Value::Int(if *op == BinaryOp::Div {
                            quotient
                        } else {
                            remainder
                        })
                    }
                    (BinaryOp::Add, Value::List(xs), Value::List(ys)) => {
                        let length = xs.len().saturating_add(ys.len());
                        rt.build(length, xs.iter().chain(ys.iter()).cloned())?
                    }
                    (BinaryOp::Eq | BinaryOp::Ne, _, _) => {
                        rt.spend_compared(a, b)?;
                        binary(*op, a, b, e.span)?
                    }
                    (BinaryOp::In | BinaryOp::NotIn, _, _) => {
                        rt.spend_read(b)?;
                        binary(*op, a, b, e.span)?
                    }
                    _ => binary(*op, a, b, e.span)?,
                };
                return Ok(Poll::Ready(value));
            }
        };
        let step = build.resume(rt, None, e.span)?;
        self.stage = EvalStage::Building(build);
        Ok(step)
    }
}

/// Runs a checked program. Every public operation gets its own fresh step budget.
pub struct Runtime<'p> {
    program: &'p Program,
    limit: u64,
    functions: HashMap<&'p str, &'p Function>,
    types: HashMap<&'p str, &'p TypeDecl>,
    ctors: HashMap<&'p str, (&'p SumDecl, &'p VariantDecl)>,
    lines: Vec<&'p str>,
    /// Whether a declared type hides a refinement, once known.
    refined: HashMap<&'p str, bool>,
    steps: u64,
    /// The function entered most recently, named when the budget runs out.
    current: Option<&'p Function>,
    active: HashSet<CallKey<'p>>,
    /// Results of fully checked calls in the current operation. Failures are never stored.
    calls: HashMap<CallKey<'p>, Value>,
    /// Invocations in progress, outermost first.
    frames: Vec<Invocation<'p>>,
    /// Requires and ensures clauses being evaluated right now, outermost first.
    clauses: Vec<ActiveClause<'p>>,
    /// Scopes in use, innermost last. Frames name their scope by index.
    envs: Vec<Env<'p>>,
    /// Observation records of the checks in progress, innermost last.
    seens: Vec<Seen>,
    /// The binders whose test is being evaluated, innermost last.
    binders: Vec<Binding>,
    /// The rows chosen in the current operation, in order, while a caller asked for them.
    chosen: Option<Vec<Span>>,
}

impl<'p> Runtime<'p> {
    pub fn new(program: &'p Program) -> Runtime<'p> {
        Runtime::with_limit(program, STEP_LIMIT)
    }

    /// A runtime with its own step budget per operation.
    pub fn with_limit(program: &'p Program, limit: u64) -> Runtime<'p> {
        let sums = program.types.iter().filter_map(|d| match d {
            TypeDecl::Sum(sum) => Some(sum),
            TypeDecl::Record(_) | TypeDecl::Refine(_) => None,
        });
        Runtime {
            program,
            limit,
            functions: program.functions.iter().map(|f| (&*f.name, f)).collect(),
            types: program.types.iter().map(|d| (&**d.name(), d)).collect(),
            ctors: sums
                .flat_map(|sum| sum.variants.iter().map(move |v| (&*v.name, (sum, v))))
                .collect(),
            lines: text::split_lines(&program.source),
            refined: HashMap::new(),
            steps: 0,
            current: None,
            active: HashSet::new(),
            calls: HashMap::new(),
            frames: Vec::new(),
            clauses: Vec::new(),
            envs: Vec::new(),
            seens: Vec::new(),
            binders: Vec::new(),
            chosen: None,
        }
    }

    /// Starts or stops keeping the rows each operation chooses, see `rows_chosen`.
    pub fn keep_rows(&mut self, on: bool) {
        self.chosen = on.then(Vec::new);
    }

    /// The rows the last operation chose, in order and by the span of the row: those of the
    /// function called and of every call below it. Empty unless `keep_rows` is on.
    pub fn rows_chosen(&self) -> &[Span] {
        self.chosen.as_deref().unwrap_or_default()
    }

    /// Invokes a function with full contract checking.
    pub fn call(&mut self, name: &str, args: &[Value]) -> Result<Value, Failure> {
        self.payable(args)?;
        if let Some(func) = self.functions.get(name)
            && !self.host_valid(func, args)
        {
            return Err(fault(
                Category::Type,
                func.span,
                format!("{name}: an argument has the wrong type or shape"),
            ));
        }
        let func = self.function(name, args)?;
        self.reset(None);
        let mut call = Call::new(func, args.into(), true, Span::START);
        Ok(self.drive(|rt, sent| call.resume(rt, sent))?)
    }

    /// Evaluates a closed expression, for example a host argument.
    pub fn evaluate(&mut self, expr: &Expr) -> Result<Value, Failure> {
        self.reset(None);
        self.envs.push(Env::new());
        self.seens.push(Seen::default());
        let mut eval = Eval::new(expr, 0, 0);
        Ok(self.drive(|rt, sent| eval.resume(rt, sent))?)
    }

    /// Checks every example in order and returns how many held. The first failure is the error.
    pub fn examples(&mut self) -> Result<usize, Failure> {
        let program = self.program;
        for (k, example) in program.examples.iter().enumerate() {
            self.reset(Some(Label::Text(format!("example {}", k + 1))));
            self.envs.push(Env::new());
            let (ok, seen) = self.drive(|rt, sent| {
                Ok(match sent {
                    None => Poll::Push(rt.begin_check(&example.expr, 0, None)),
                    Some(value) => Poll::Ready(rt.end_check(&example.expr, value, false)),
                })
            })?;
            if !ok {
                let what = format!("evaluated to false{}", self.why(&example.expr, &seen, &[]));
                return Err(Failure::Fault(self.diag(
                    Category::Example,
                    example.span,
                    &what,
                )));
            }
        }
        Ok(program.examples.len())
    }

    /// False only when the outer parameter types or preconditions reject the arguments.
    pub fn admitted(&mut self, name: &str, args: &[Value]) -> Result<bool, Failure> {
        self.payable(args)?;
        if let Some(func) = self.functions.get(name)
            && !self.host_valid(func, args)
        {
            return Ok(false);
        }
        let func = self.function(name, args)?;
        let args: Args = args.into();
        self.reset(Some(Label::Call(&func.name, args.clone())));
        let mut admit = Admit::new(func, args, true);
        match self.drive(|rt, sent| admit.resume(rt, sent)) {
            Ok(_) => Ok(true),
            Err(Stop::Inadmissible(_)) => Ok(false),
            Err(Stop::Failure(failure)) => Err(failure),
        }
    }

    /// The first refinement inside `ty` that `value` violates, with the predicate part that
    /// failed, or nothing when the value conforms. Runs as its own operation.
    pub fn violation(&mut self, value: &Value, ty: &Type) -> Result<Option<String>, Failure> {
        self.reset(None);
        let mut conform = Conform::new(value.clone(), ty.clone());
        Ok(self.drive(|rt, sent| Ok(conform.resume(rt, sent)?))?)
    }

    /// Whether any refinement hides inside the type. Cached per declared type.
    pub fn refined(&mut self, ty: &Type) -> Result<bool, Failure> {
        self.refined_at(ty, CONFORM_FRAMES + 1)
    }

    /// `frames` counts the frames in use where the question is asked, see `FRAME_LIMIT`.
    fn refined_at(&mut self, ty: &Type, frames: u32) -> Result<bool, Failure> {
        // The element of a list costs one more frame, the parts of a declared type two.
        let name = match ty {
            Type::List(elem) => return self.refined_at(elem, frames + 1),
            Type::Named(name) => name,
            Type::Int | Type::Bool | Type::Multiset(_) | Type::Applied(..) => {
                return if frames < FRAME_LIMIT {
                    Ok(false)
                } else {
                    Err(Failure::Resource)
                };
            }
        };
        if frames > FRAME_LIMIT {
            return Err(Failure::Resource);
        }
        let Some((&key, &decl)) = self.types.get_key_value(&**name) else {
            return Ok(false);
        };
        if let Some(&known) = self.refined.get(key) {
            return Ok(known);
        }
        // A type under examination counts as plain, which ends the walk on a malformed cyclic
        // declaration.
        self.refined.insert(key, false);
        let mut found = false;
        match decl {
            TypeDecl::Refine(_) => found = true,
            TypeDecl::Record(record) => {
                for f in &record.fields {
                    found = found || self.refined_at(&f.ty, frames + 2)?;
                }
            }
            TypeDecl::Sum(sum) => {
                for t in sum.variants.iter().flat_map(|v| &v.payload) {
                    found = found || self.refined_at(t, frames + 2)?;
                }
            }
        }
        self.refined.insert(key, found);
        Ok(found)
    }

    // ---- diagnostics ----

    /// A frame diagnostic, plus the clauses still being evaluated when a fault hit inside one.
    /// A clause that came out false is popped before it is diagnosed, so its text is unchanged.
    fn diag(&self, category: Category, span: Span, what: &str) -> Diagnostic {
        let mut diagnostic = self.framed(category, span, what);
        for clause in self.clauses.iter().rev() {
            let quoted = text::excerpt(&self.lines, clause.expr.span);
            let ActiveClause {
                function,
                kind,
                number,
                ..
            } = clause;
            // Writing to a String cannot fail.
            let _ = write!(
                diagnostic.message,
                ", while checking {function} {kind} clause {number} `{quoted}`"
            );
            if let Some(result) = &clause.result {
                let _ = write!(diagnostic.message, " with result {result}");
            }
        }
        diagnostic
    }

    /// A run diagnostic led by the innermost invocation and followed by the calls that reached
    /// it, nearest first. Long chains keep the two nearest callers and the outermost one.
    fn framed(&self, category: Category, span: Span, what: &str) -> Diagnostic {
        let Some(innermost) = self.frames.last() else {
            return Diagnostic {
                phase: Phase::Run,
                category,
                span,
                message: what.to_string(),
            };
        };
        let caller = |i: usize| {
            format!(
                "{} at line {}",
                self.frames[i].label,
                self.frames[i + 1].site.line
            )
        };
        let n = self.frames.len() - 1;
        let callers: Vec<String> = if n > 4 {
            vec![
                caller(n - 1),
                caller(n - 2),
                format!("{} more", n - 3),
                caller(0),
            ]
        } else {
            (0..n).rev().map(caller).collect()
        };
        let tail = if callers.is_empty() {
            String::new()
        } else {
            format!(", called from {}", callers.join(", "))
        };
        Diagnostic {
            phase: Phase::Run,
            category,
            span,
            message: format!("{}: {what}{tail}", innermost.label),
        }
    }

    fn why(&self, root: &Expr, seen: &Seen, shown: &[&str]) -> String {
        let explained = explain(root, seen, &self.lines, shown);
        if explained.is_empty() {
            explained
        } else {
            format!(": {explained}")
        }
    }

    fn overlap(&self, func: &Function, rows: &[String]) -> Stop {
        let what = format!("{} rows match, {}", rows.len(), rows.join(", "));
        Failure::Fault(self.diag(Category::Definition, func.span, &what)).into()
    }

    // ---- host input validation ----

    /// Refuses host arguments whose lists a fresh budget cannot pay for, with the limit a call
    /// ends in when it reads them. It comes first, so the shape check below walks no value
    /// larger than that, whatever the value shares.
    fn payable(&mut self, args: &[Value]) -> Result<(), Failure> {
        self.reset(None);
        args.iter().try_for_each(|arg| self.spend_read(arg))
    }

    /// Shape check of host supplied arguments. Arity errors are left to `function`.
    fn host_valid(&self, func: &Function, args: &[Value]) -> bool {
        func.params
            .iter()
            .zip(args)
            .all(|(p, a)| self.shape(a, &p.ty))
    }

    /// Checks nominal tags, arity, field names, Bool versus Int and list nesting, without
    /// recursion. Refinement predicates are not evaluated here, only their base shape.
    fn shape(&self, value: &Value, ty: &Type) -> bool {
        let mut todo = vec![(value, ty)];
        while let Some((v, mut t)) = todo.pop() {
            while let Type::Named(name) = t
                && let Some(TypeDecl::Refine(refine)) = self.types.get(&**name)
            {
                t = &refine.base;
            }
            let decl = match t {
                Type::Named(name) => self.types.get(&**name).copied(),
                Type::Int | Type::Bool | Type::List(_) | Type::Multiset(_) | Type::Applied(..) => {
                    None
                }
            };
            match (t, decl, v) {
                (Type::Int, _, Value::Int(_)) | (Type::Bool, _, Value::Bool(_)) => {}
                (Type::Int | Type::Bool, _, _) => return false,
                (_, Some(TypeDecl::Record(decl)), Value::Record(record)) => {
                    if record.type_name != decl.name || record.fields.len() != decl.fields.len() {
                        return false;
                    }
                    for (f, (name, x)) in decl.fields.iter().zip(&record.fields) {
                        if *name != f.name {
                            return false;
                        }
                        todo.push((x, &f.ty));
                    }
                }
                (_, Some(TypeDecl::Sum(decl)), Value::Variant(variant)) => {
                    let known = decl.variants.iter().find(|d| d.name == variant.tag);
                    let Some(known) = known.filter(|d| d.payload.len() == variant.payload.len())
                    else {
                        return false;
                    };
                    if variant.type_name != decl.name {
                        return false;
                    }
                    todo.extend(variant.payload.iter().zip(&known.payload));
                }
                (_, Some(TypeDecl::Record(_) | TypeDecl::Sum(_)), _) => return false,
                (Type::List(elem), _, Value::List(xs)) => {
                    todo.extend(xs.iter().map(|x| (x, &**elem)))
                }
                (Type::List(_), _, _) => return false,
                (Type::Named(_) | Type::Multiset(_) | Type::Applied(..), _, _) => {}
            }
        }
        true
    }

    // ---- driver ----

    /// Forgets the previous operation. `label` names the root work in diagnostics when it is not
    /// itself a call.
    fn reset(&mut self, label: Option<Label<'p>>) {
        self.steps = 0;
        self.current = None;
        self.active.clear();
        self.calls.clear();
        self.clauses.clear();
        self.envs.clear();
        self.seens.clear();
        self.binders.clear();
        if let Some(chosen) = &mut self.chosen {
            chosen.clear();
        }
        self.frames.clear();
        self.frames.extend(label.map(|label| Invocation {
            label,
            site: Span::START,
        }));
    }

    /// Notes that a body chose the row at `row`.
    fn chose(&mut self, row: Span) {
        if let Some(chosen) = &mut self.chosen {
            chosen.push(row);
        }
    }

    /// Takes steps from the budget of the operation. When it is used up, the operation ends
    /// with a limit that names the function entered most recently.
    fn spend(&mut self, steps: u64) -> Result<(), Failure> {
        self.steps = self.steps.saturating_add(steps);
        if self.steps <= self.limit {
            return Ok(());
        }
        let (span, place) = match self.current {
            Some(func) => (func.span, format!(" in {}", func.name)),
            None => (Span::START, String::new()),
        };
        Err(Failure::Limit(Limit {
            stage: Stage::Execution,
            span,
            message: format!("step budget of {} exhausted{place}", self.limit),
        }))
    }

    /// The elements whose steps would use up the budget. No operation needs a higher count.
    fn affordable(&self) -> u64 {
        let left = self.limit.saturating_sub(self.steps);
        left.saturating_add(1).saturating_mul(LIST_GROUP)
    }

    /// Takes the steps an operation costs for `elements` list elements: one for every
    /// `LIST_GROUP` of them, so nothing for fewer.
    fn spend_elements(&mut self, elements: u64) -> Result<(), Failure> {
        self.spend(elements / LIST_GROUP)
    }

    /// The list of the `length` elements that `elements` yields, as `+` and the slices build
    /// it. The steps for its length are taken first, so a list the budget cannot pay for is
    /// never built.
    fn build(
        &mut self,
        length: usize,
        elements: impl IntoIterator<Item = Value>,
    ) -> Result<Value, Failure> {
        self.spend_elements(u64::try_from(length).unwrap_or(u64::MAX))?;
        Ok(Value::list(elements))
    }

    /// Takes the steps reading the lists inside `value` costs, before it is read.
    fn spend_read(&mut self, value: &Value) -> Result<(), Failure> {
        self.spend_elements(elements_in(value, self.affordable()))
    }

    /// Takes the steps comparing `a` with `b` costs, before they are compared.
    fn spend_compared(&mut self, a: &Value, b: &Value) -> Result<(), Failure> {
        self.spend_elements(elements_compared(a, b, self.affordable()))
    }

    /// Trampoline. `root` is the work of the operation, and the stack of suspended frames
    /// above it is the only call stack. Each turn of the loop is one step of the budget.
    fn drive<'e, T>(
        &mut self,
        mut root: impl FnMut(&mut Runtime<'p>, Option<Value>) -> Result<Poll<'p, 'e, T>, Stop>,
    ) -> Result<T, Stop>
    where
        'p: 'e,
    {
        let mut stack: Vec<Frame<'p, 'e>> = Vec::new();
        let mut sent = None;
        loop {
            self.spend(1)?;
            let step = match stack.last_mut() {
                Some(frame) => frame.resume(self, sent.take())?,
                None => match root(self, sent.take())? {
                    Poll::Push(frame) => Poll::Push(frame),
                    Poll::Ready(out) => return Ok(out),
                },
            };
            match step {
                Poll::Push(frame) => stack.push(frame),
                Poll::Ready(value) => {
                    stack.pop();
                    sent = Some(value);
                }
            }
        }
    }

    // ---- invocation and contracts ----

    fn function(&self, name: &str, args: &[Value]) -> Result<&'p Function, Failure> {
        let Some(func) = self.functions.get(name).copied() else {
            return Err(fault(
                Category::Name,
                Span::START,
                format!("unknown function {name}"),
            ));
        };
        if args.len() != func.params.len() {
            let message = format!(
                "{}: expected {} arguments",
                Signature(name, args),
                func.params.len()
            );
            return Err(fault(Category::Type, func.span, message));
        }
        Ok(func)
    }

    /// Starts one Boolean check. Its observations go to a fresh record, and a `clause` stays
    /// on the clause stack while it evaluates.
    fn begin_check(
        &mut self,
        e: &'p Expr,
        env: usize,
        clause: Option<ActiveClause<'p>>,
    ) -> Frame<'p, 'p> {
        self.clauses.extend(clause);
        self.seens.push(Seen::default());
        Frame::Eval(Eval::new(e, env, self.seens.len() - 1))
    }

    /// Ends a check with its value: the outcome and what it observed. The clause is popped
    /// here, on success or false, and stays in place when evaluation faults instead.
    fn end_check(&mut self, e: &Expr, value: Value, clause: bool) -> (bool, Seen) {
        let mut seen = self.seens.pop().unwrap_or_default();
        let ok = value.truthy();
        seen.insert(e, value);
        if clause {
            self.clauses.pop();
        }
        (ok, seen)
    }

    fn observe(&mut self, seen: usize, e: &Expr, value: &Value) {
        if let Some(seen) = self.seens.get_mut(seen) {
            seen.insert(e, value.clone());
        }
    }

    /// The stage that checks the ensures clauses, with `result` in scope.
    fn ensuring(&mut self, scope: usize, result: Value) -> CallStage<'p> {
        if let Some(env) = self.envs.get_mut(scope) {
            env.push(("result", result.clone()));
        }
        CallStage::Ensures {
            scope,
            result,
            next: 0,
            number: 0,
            waiting: None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::SHOWN_LIMIT;
    use crate::{checker, parser};

    const WITHDRAWAL: &str = include_str!("../examples/withdrawal.rule");
    const SEAT: &str = include_str!("../examples/seat.rule");
    const SEARCH: &str = include_str!("../examples/search.rule");
    const GRAPH: &str = include_str!("../examples/graph.rule");

    fn program(source: &str) -> Program {
        let program = parser::parse(source).expect("the source parses");
        checker::check(&program).expect("the source checks");
        program
    }

    fn int(n: i64) -> Value {
        Value::Int(Int::from(n))
    }

    fn ints(ns: &[i64]) -> Value {
        Value::list(ns.iter().map(|n| int(*n)))
    }

    fn record(name: &str, fields: &[(&str, Value)]) -> Value {
        Value::record(
            name.into(),
            fields
                .iter()
                .map(|(field, value)| ((*field).into(), value.clone()))
                .collect(),
        )
    }

    fn variant(sum: &str, tag: &str, payload: &[Value]) -> Value {
        Value::variant(sum.into(), tag.into(), payload.to_vec())
    }

    fn account(balance: Value) -> Value {
        record("Account", &[("id", int(42)), ("balance", balance)])
    }

    fn category(result: Result<Value, Failure>) -> Category {
        match result {
            Err(Failure::Fault(diagnostic)) => diagnostic.category,
            other => panic!("expected a fault, got {other:?}"),
        }
    }

    /// A host value of the wrong shape is no admitted input, and calling with it is a type fault.
    fn rejected(source: &str, args: &[Value]) {
        let program = program(source);
        let mut rt = Runtime::new(&program);
        assert_eq!(rt.admitted("main", args), Ok(false));
        assert_eq!(category(rt.call("main", args)), Category::Type);
    }

    #[test]
    fn a_host_bool_is_not_an_int() {
        let hold = |buyer: Value| variant("Command", "Hold", &[buyer, int(1)]);
        rejected(WITHDRAWAL, &[account(int(100)), Value::Bool(true)]);
        rejected(WITHDRAWAL, &[account(Value::Bool(true)), int(5)]);
        rejected(
            SEAT,
            &[
                variant("Seat", "Free", &[]),
                hold(Value::Bool(true)),
                int(0),
            ],
        );
    }

    #[test]
    fn a_host_record_needs_the_declared_name_and_fields() {
        let wrong_field = record("Account", &[("id", int(42)), ("amount", int(100))]);
        let missing_field = record("Account", &[("id", int(42))]);
        let wrong_name = record("Other", &[("id", int(42)), ("balance", int(100))]);
        for bad in [wrong_field, missing_field, wrong_name] {
            rejected(WITHDRAWAL, &[bad, int(5)]);
        }
    }

    #[test]
    fn a_host_variant_needs_a_declared_tag_arity_and_sum() {
        let free = variant("Seat", "Free", &[]);
        let wrong_arity = variant("Command", "Hold", &[int(7)]);
        let unknown_tag = variant("Command", "Unknown", &[]);
        for bad in [wrong_arity, unknown_tag, free.clone()] {
            rejected(SEAT, &[free.clone(), bad, int(0)]);
        }
    }

    #[test]
    fn admission_fails_on_a_parameter_refinement() {
        let program = program(WITHDRAWAL);
        let mut rt = Runtime::new(&program);
        assert_eq!(rt.admitted("main", &[account(int(100)), int(5)]), Ok(true));
        assert_eq!(rt.admitted("main", &[account(int(100)), int(0)]), Ok(false));
        assert_eq!(rt.admitted("main", &[account(int(-1)), int(5)]), Ok(false));
    }

    #[test]
    fn admission_fails_on_a_refinement_nested_in_lists() {
        let source = "type Pos = Int where self > 0\nfn main(xss: List<List<Pos>>) -> Int\n  when true => len(xss)\n";
        let program = program(source);
        let mut rt = Runtime::new(&program);
        assert_eq!(
            rt.admitted("main", &[Value::list([ints(&[1]), ints(&[2, 3])])]),
            Ok(true)
        );
        assert_eq!(
            rt.admitted("main", &[Value::list([ints(&[1]), ints(&[0])])]),
            Ok(false)
        );
    }

    #[test]
    fn admission_is_about_the_caller_not_the_result() {
        let pre =
            program("fn main(a: Int, b: Int) -> Int\n  requires a < b\n  when true => b - a\n");
        let mut rt = Runtime::new(&pre);
        assert_eq!(rt.admitted("main", &[int(1), int(3)]), Ok(true));
        assert_eq!(rt.admitted("main", &[int(3), int(1)]), Ok(false));
        assert_eq!(
            category(rt.call("main", &[int(3), int(1)])),
            Category::Requires
        );

        let post = program(
            "fn main(a: Int) -> Int\n  ensures result > a\n  when a > 0 => a + 1\n  when a <= 0 => a\n",
        );
        let mut rt = Runtime::new(&post);
        assert_eq!(rt.admitted("main", &[int(0)]), Ok(true));
        assert_eq!(category(rt.call("main", &[int(0)])), Category::Post);
    }

    #[test]
    fn a_negative_clock_is_a_caller_fault() {
        let program = program(SEAT);
        let mut rt = Runtime::new(&program);
        let at = |now: i64| {
            [
                variant("Seat", "Free", &[]),
                variant("Command", "Hold", &[int(7), int(1)]),
                int(now),
            ]
        };
        assert_eq!(rt.admitted("main", &at(-1)), Ok(false));
        assert_eq!(rt.admitted("main", &at(0)), Ok(true));
        assert_eq!(category(rt.call("main", &at(-1))), Category::Requires);
    }

    #[test]
    fn neighbor_order_of_the_input_changes_order_only() {
        let program = program(GRAPH);
        let mut rt = Runtime::new(&program);
        let graph = Value::list([ints(&[2, 1]), ints(&[3]), ints(&[]), ints(&[0])]);
        assert_eq!(rt.admitted("main", &[graph.clone(), int(0)]), Ok(true));
        assert_eq!(rt.call("main", &[graph, int(0)]), Ok(ints(&[0, 2, 1, 3])));
    }

    #[test]
    fn a_cursor_that_does_not_advance_is_a_cycle_within_a_small_budget() {
        let advancing = "scan(xs, target, i + 1)";
        assert_eq!(SEARCH.matches(advancing).count(), 1);
        let program = program(&SEARCH.replace(advancing, "scan(xs, target, i)"));
        let mut rt = Runtime::with_limit(&program, 2000);
        let found = |i: i64| variant("Position", "Found", &[int(i)]);
        assert_eq!(rt.call("main", &[ints(&[7, 4]), int(7)]), Ok(found(0)));
        assert_eq!(
            category(rt.call("main", &[ints(&[4, 7]), int(7)])),
            Category::Cycle
        );
    }

    #[test]
    fn the_step_budget_ends_a_deep_recursion_with_a_limit() {
        let source = "fn main(n: Int) -> Int\n  requires n >= 0\n  when n == 0 => 0\n  when n > 0 => main(n - 1) + 1\n";
        let program = program(source);
        assert_eq!(
            Runtime::new(&program).call("main", &[int(100)]),
            Ok(int(100))
        );
        let limit = match Runtime::with_limit(&program, 50).call("main", &[int(5000)]) {
            Err(Failure::Limit(limit)) => limit,
            other => panic!("expected a limit, got {other:?}"),
        };
        assert_eq!((limit.stage, limit.span.line), (Stage::Execution, 1));
        assert_eq!(limit.message, "step budget of 50 exhausted in main");
    }

    /// The steps one call of `main` takes.
    fn steps(program: &Program, args: &[Value]) -> u64 {
        let mut rt = Runtime::new(program);
        rt.call("main", args).expect("the call finishes");
        rt.steps
    }

    /// A list of `n` elements that are all `value`.
    fn repeated(value: &Value, n: usize) -> Value {
        Value::list(std::iter::repeat_n(value.clone(), n))
    }

    #[test]
    fn the_group_of_list_elements_is_sixteen() {
        // Step counts are recorded behavior and depend on it, see the cases t.budget.* and
        // the measurements in the record of the decision. Change both with it.
        assert_eq!(LIST_GROUP, 16);
    }

    #[test]
    fn a_list_costs_one_step_for_every_full_group() {
        let program =
            program("fn main(xs: List<Int>, ys: List<Int>) -> Int\n  when true => len(xs + ys)\n");
        // The arguments are kept below a group, so that only the sum is charged for its length.
        let cost =
            |a: usize, b: usize| steps(&program, &[repeated(&int(1), a), repeated(&int(1), b)]);
        let short = cost(1, 1);
        assert_eq!(cost(8, 7), short, "15 elements cost nothing more");
        assert_eq!(cost(8, 8), short + 1, "16 elements cost one step");
        assert_eq!(cost(15, 15), short + 1, "30 elements are one full group");
        assert_eq!(cost(15, 14), short + 1);
    }

    #[test]
    fn a_list_is_charged_before_it_is_built() {
        let program = program("fn main() -> Int\n  when true => 0\n");
        let mut rt = Runtime::with_limit(&program, 3);
        let taken = std::cell::Cell::new(0_u64);
        let elements = (0..LIST_GROUP * 4).map(|n| {
            taken.set(taken.get() + 1);
            Value::Int(Int::from(i64::try_from(n).expect("a small number")))
        });
        let refused = rt.build(64, elements);
        assert!(matches!(refused, Err(Failure::Limit(_))), "{refused:?}");
        assert_eq!(taken.get(), 0, "no element was produced");
        // Within the budget the same list is built, for its four steps.
        let mut rt = Runtime::with_limit(&program, 4);
        assert_eq!(rt.build(64, repeat_ints(64)), Ok(ints(&[7; 64])));
        assert_eq!(rt.steps, 4);
    }

    fn repeat_ints(n: usize) -> impl Iterator<Item = Value> {
        std::iter::repeat_n(int(7), n)
    }

    #[test]
    fn elements_are_counted_at_every_level_and_long_numbers_by_their_length() {
        let all = u64::MAX;
        assert_eq!(elements_in(&int(5), all), 0);
        assert_eq!(elements_in(&ints(&[1, 2, 3]), all), 3);
        let nested = Value::list([ints(&[1, 2]), ints(&[]), ints(&[3])]);
        assert_eq!(elements_in(&nested, all), 3 + 3);
        // A list in a field counts, and so does what is inside it. A plain field is free.
        let boxed = record("Box", &[("items", ints(&[1, 2, 3, 4])), ("tag", int(0))]);
        assert_eq!(elements_in(&boxed, all), 1 + 4);
        assert_eq!(
            elements_in(&Value::list([boxed.clone(), boxed]), all),
            2 + 10
        );
        // So a list of flat records costs its length, however wide they are.
        let flat = record("Row", &[("a", int(1)), ("b", int(2)), ("c", int(3))]);
        assert_eq!(elements_in(&repeated(&flat, 500), all), 500);
        let payload = variant("Shape", "Path", &[ints(&[1, 2]), int(9)]);
        assert_eq!(elements_in(&payload, all), 1 + 2);
        // The entries of a multiset, not the elements it counts.
        let counted = Value::Multiset(Rc::new(Multiset::of(&[int(4), int(4), int(5)])));
        assert_eq!(elements_in(&counted, all), 2);
        // A number of 19 digits has length three, and one alone is no element.
        let long = Value::Int(Int::from(i64::MAX));
        assert_eq!(elements_in(&long, all), 0);
        assert_eq!(elements_in(&Value::list([long, int(1)]), all), 3 + 1);
    }

    /// A list of `width` elements at each of `depth` levels, where every level shares one
    /// list below it. It holds `width` to the power `depth` numbers in a few allocations.
    fn shared(width: usize, depth: usize) -> Value {
        (0..depth).fold(int(1), |below, _| repeated(&below, width))
    }

    #[test]
    fn counting_stops_at_what_the_budget_can_pay_for() {
        // Three levels of a thousand hold 10^9 numbers in three allocations.
        let vast = shared(1000, 3);
        let found = elements_in(&vast, 5000);
        assert!((5000..10_000).contains(&found), "{found}");
        assert_eq!(elements_in(&vast, 0), 0);
        // Two vast values are compared as far as the budget reaches, and a vast one beside a
        // short one costs what the short one holds.
        let found = elements_compared(&vast, &shared(1000, 3), 5000);
        assert!((5000..40_000).contains(&found), "{found}");
        assert_eq!(elements_compared(&vast, &ints(&[]), u64::MAX), 0);
        assert_eq!(
            elements_compared(&repeated(&ints(&[1]), 40), &vast, u64::MAX),
            80
        );
        assert_eq!(
            elements_compared(&ints(&[1, 2, 3]), &ints(&[4; 20]), u64::MAX),
            3
        );
    }

    #[test]
    fn a_vast_shared_value_is_cut_off_in_a_message_and_refused_as_an_answer() {
        let vast = shared(2, 24);
        assert!(matches!(display(&vast), Err(Failure::Resource)));
        let text = vast.to_string();
        assert!(text.ends_with("..."));
        assert_eq!(text.len(), SHOWN_LIMIT + 3);
        // The answer has more room than a message.
        let long = repeated(&int(1), 400_000);
        assert_eq!(display(&long).map(|text| text.len()).ok(), Some(1_200_000));
        // A cut entry of a multiset comes last, after those that are whole.
        let counted = Value::Multiset(Rc::new(Multiset::of(&[int(5), vast])));
        let text = counted.to_string();
        assert!(text.starts_with("{5: 1, [["), "{}", &text[..20]);
        assert!(text.ends_with("..."));
        // Below the limit nothing changes.
        assert_eq!(shared(2, 2).to_string(), "[[1, 1], [1, 1]]");
    }

    #[test]
    fn reading_a_vast_shared_value_ends_in_the_step_budget() {
        let source = "fn same(a: List<List<List<Int>>>, b: List<List<List<Int>>>) -> Bool\n  when true => a == b\n\
                      fn main(a: List<List<List<Int>>>, b: List<List<List<Int>>>, call: Bool) -> Bool\n  \
                      when call => same(a, b)\n  when not call => a == b and a in [b] and multiset(a) == multiset(b)\n";
        let program = program(source);
        let mut rt = Runtime::new(&program);
        // Eight million numbers on each side, more than the budget pays for.
        let (a, b) = (shared(200, 3), shared(200, 3));
        for call in [true, false] {
            let args = [a.clone(), b.clone(), Value::Bool(call)];
            match rt.call("main", &args) {
                Err(Failure::Limit(limit)) => {
                    assert_eq!(limit.message, "step budget of 100000 exhausted")
                }
                other => panic!("expected a limit, got {}", other.is_ok()),
            }
        }
    }

    #[test]
    fn a_host_argument_beyond_the_budget_is_refused_before_its_shape_is_walked() {
        let source = "fn main(xss: List<List<Int>>) -> Int\n  when true => len(xss)\n";
        let program = program(source);
        let mut rt = Runtime::new(&program);
        // Four million numbers under one shared row. The last element has the wrong shape,
        // and the shape check would meet it first.
        let rows = std::iter::repeat_n(repeated(&int(1), 2000), 2000);
        let vast = [Value::list(rows.chain([Value::Bool(true)]))];
        for refused in [
            rt.call("main", &vast).err(),
            rt.admitted("main", &vast).err(),
        ] {
            assert!(matches!(refused, Some(Failure::Limit(_))), "{refused:?}");
        }
        // Within the budget the wrong shape is found as before.
        rejected(source, &[Value::list([ints(&[1]), Value::Bool(true)])]);
    }

    #[test]
    fn a_long_list_of_refined_elements_is_checked_one_element_at_a_time() {
        let source = "type Pos = Int where self > 0\nfn main(xs: List<Pos>) -> Int\n  when true => len(xs)\n";
        let program = program(source);
        let mut rt = Runtime::new(&program);
        let mut conform = Conform::new(
            repeated(&int(1), 1_000_000),
            Type::List(Rc::new(Type::Named("Pos".into()))),
        );
        rt.reset(None);
        let step = conform.resume(&mut rt, None);
        assert!(
            matches!(step, Ok(Poll::Push(_))),
            "the first predicate is evaluated"
        );
        assert!(conform.tasks.len() <= 3, "{} tasks", conform.tasks.len());
        // The order of the elements is kept: the first one that violates is reported.
        let mixed = ints(&[3, 0, -1]);
        let found = rt.violation(&mixed, &Type::List(Rc::new(Type::Named("Pos".into()))));
        assert_eq!(
            found,
            Ok(Some("Pos where `self > 0` with self = 0".to_string()))
        );
    }

    #[test]
    fn huge_integers_evaluate_and_display_in_full() {
        let zeros = "0".repeat(4600);
        let source = format!(
            "fn main(x: Int) -> Int\n  when true => 1{zeros} - x\nexample {} + 1 == 1{}\n",
            "9".repeat(4500),
            "0".repeat(4500)
        );
        let program = program(&source);
        let mut rt = Runtime::new(&program);
        assert_eq!(rt.examples(), Ok(1));
        assert_eq!(
            rt.call("main", &[int(0)]).map(|v| v.to_string()),
            Ok(format!("1{zeros}"))
        );
        assert_eq!(
            rt.call("main", &[int(1)]).map(|v| v.to_string()),
            Ok("9".repeat(4600))
        );
        let negative = parser::expression(&format!("-1{zeros}"), 0).expect("the literal parses");
        assert_eq!(
            rt.evaluate(&negative).map(|v| v.to_string()),
            Ok(format!("-1{zeros}"))
        );
    }
}
