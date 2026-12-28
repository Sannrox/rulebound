//! Bounded exploration of generated inputs, one report per function.
//!
//! `Gen` builds a finite list of candidate values for every type, deterministically, and
//! `probe` runs one function on combinations of them: an input the parameter types and
//! preconditions reject is skipped, and a failure counts as a counterexample only after it
//! replayed twice with the same diagnostic.
//!
//! That is the normal pass. `test` adds two more, see `Passes`. In the second, every body under a row,
//! and every body with a row no admitted input took, gets up to the bound of further inputs.
//! They are neighbours of admitted inputs that took the row above the body, the same input
//! with one place changed (`Change`), and they run exactly like the inputs of the normal
//! pass. `Trail` keeps the inputs that took each row, so a row few inputs take keeps its
//! seeds. A third pass looks for rows of the functions it calls, again with up to the bound of
//! neighbours, since a fault can hide where a call takes a row no input led to. The witness
//! step of `prove` runs the normal pass only.
//!
//! The order of candidates is part of the contract. It decides which inputs fit under a
//! bound and which counterexample is reported first, so every step below keeps a fixed
//! order: `mix` walks combinations diagonally, `interleave` deals groups out round robin,
//! and duplicates go while the first occurrence stays in place. Sets and maps are only
//! asked whether they hold a key, never walked.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::ops::Range;

use crate::model::{
    BinaryOp, Body, ClauseKind, Diagnostic, Expr, ExprKind, Failure, Function, Int, Multiset, Name,
    Program, RowResult, Span, Type, TypeDecl, UnaryOp, Value,
};
use crate::runtime::Runtime;

/// Scalar integer candidates per slot.
const INTS: usize = 10;
/// Candidates per type at the outermost level. A type nested `depth` levels down gets
/// `CAP / (depth + 1)`.
const CAP: usize = 30;
/// Types nested deeper than this get no candidates.
const MAX_DEPTH: usize = 6;

/// Inputs that took one row and seed the second pass of a body, at most.
const SEEDS_PER_ROW: usize = 8;
/// Integer candidates for one place of a neighbour. The normal pass stops at `INTS`, so a
/// program with more literals than that only meets the later ones here.
const NEAR_INTS: usize = 64;
/// A place nested deeper than this inside an argument is not changed.
const NEAR_DEPTH: usize = 3;

/// One kind of change that turns an input into a neighbour. A change is made in one place:
/// a whole argument, one field of a record or one payload of a variant, at any depth up to
/// `NEAR_DEPTH`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Change {
    /// An integer becomes a literal of the program or a number next to one.
    Number,
    /// A Boolean or a variant becomes another candidate of its type.
    Candidate,
    /// One candidate of the element type is put in front of a list.
    Front,
    /// One element of a list is replaced by a candidate of its type.
    Element,
}

/// The changes the second pass makes. A list deals them out in this order.
const CHANGES: [Change; 4] = [
    Change::Number,
    Change::Candidate,
    Change::Front,
    Change::Element,
];

/// The nesting limit for generating candidates, counted in frames: one frame per refinement
/// in a chain and one per pool a combination draws from. A program that needs more ends with
/// a resource limit instead of a result. The limit and the frame costs in this module
/// reproduce the depth limit of the first implementation, 5000 nested calls, so the same
/// programs are refused and recorded behavior stays the same.
const FRAME_LIMIT: u32 = 5000;
/// Frames in use while one function is probed, as counted for `test`. The first
/// implementation probed one frame higher up for the witness step of `prove`, which is not
/// told apart here. The runtime keeps its own count for the checks it runs.
const PROBE_FRAMES: u32 = 10;

/// Refuses work that needs more frames than the limit.
fn reach(frames: u32) -> Result<(), Failure> {
    if frames > FRAME_LIMIT {
        Err(Failure::Resource)
    } else {
        Ok(())
    }
}

/// How the bounded exploration of one function ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Every admitted input passed.
    Checked,
    /// A failure was found and replayed.
    Counterexample,
    /// Nothing could be concluded. The detail says why.
    Unresolved,
}

/// Outcome of bounded exploration for one function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    pub function: Name,
    /// Generated inputs tried.
    pub tried: usize,
    /// Inputs the parameter types and preconditions admitted.
    pub admitted: usize,
    pub status: Verdict,
    pub detail: String,
    /// The rows no admitted input took. Known only when the second pass ran and the search
    /// ran to its end, and absent when every row was taken.
    pub untaken: Option<Untaken>,
}

/// Which inputs a search tries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Passes {
    /// Combinations of the candidates, up to the bound.
    Normal,
    /// The normal pass, then a second pass per body and a third over the rows of called
    /// functions, each with up to the bound of further inputs. See the module text.
    All,
}

/// The rows of a function that no admitted input took.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Untaken {
    /// How many rows the function has, bodies under rows included.
    pub rows: usize,
    /// The lines of the rows not taken, in source order. Never empty.
    pub lines: Vec<u32>,
}

// ---- intervals and literals read off the source ----

/// An interval of integers. A missing side is unbounded.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Bounds {
    lo: Option<Int>,
    hi: Option<Int>,
}

impl Bounds {
    /// The interval inside both: the larger lower bound and the smaller upper bound.
    fn meet(self, other: Bounds) -> Bounds {
        Bounds {
            lo: match (self.lo, other.lo) {
                (Some(a), Some(b)) => Some(a.max(b)),
                (a, b) => a.or(b),
            },
            hi: match (self.hi, other.hi) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            },
        }
    }

    fn holds(&self, x: &Int) -> bool {
        self.lo.as_ref().is_none_or(|lo| x >= lo) && self.hi.as_ref().is_none_or(|hi| x <= hi)
    }

    /// Whether the lower bound lies above the upper bound, so the interval is empty.
    fn crossed(&self) -> bool {
        matches!((&self.lo, &self.hi), (Some(lo), Some(hi)) if lo > hi)
    }
}

/// Integer value of a literal or a negated literal.
fn constant(e: &Expr) -> Option<Int> {
    let (mut e, mut negated) = (e, false);
    loop {
        match &e.kind {
            ExprKind::Int(n) => return Some(if negated { n.neg() } else { n.clone() }),
            ExprKind::Unary {
                op: UnaryOp::Neg,
                operand,
            } => (e, negated) = (operand, !negated),
            _ => return None,
        }
    }
}

/// Interval for `var` implied by conjoined comparisons against literals. Other shapes imply
/// nothing. `frames` counts the frames in use where the question is asked, see `FRAME_LIMIT`.
/// Each nested `and` costs one more.
fn bounds(e: &Expr, var: &str, frames: u32) -> Result<Bounds, Failure> {
    let mut found = Bounds::default();
    let mut pending = vec![(e, frames)];
    while let Some((e, frames)) = pending.pop() {
        reach(frames)?;
        match &e.kind {
            ExprKind::Binary {
                op: BinaryOp::And,
                left,
                right,
            } => pending.extend([(&**left, frames + 1), (&**right, frames + 1)]),
            ExprKind::Binary { op, left, right } => {
                found = found.meet(comparison(*op, left, right, var, frames)?);
            }
            _ => {}
        }
    }
    Ok(found)
}

/// Interval for `var` implied by one comparison of it against a literal, on either side.
fn comparison(
    op: BinaryOp,
    left: &Expr,
    right: &Expr,
    var: &str,
    frames: u32,
) -> Result<Bounds, Failure> {
    let is_var = |e: &Expr| matches!(&e.kind, ExprKind::Name(name) if &**name == var);
    // With the variable on the right, the comparison is read from its side.
    let (subject, other, op) = if is_var(right) {
        (right, left, mirrored(op))
    } else {
        (left, right, Some(op))
    };
    // Reading the other side costs one frame for it and one per leading minus.
    reach(frames + 1 + negations(other))?;
    let Some(c) = constant(other).filter(|_| is_var(subject)) else {
        return Ok(Bounds::default());
    };
    let one = Int::from(1i64);
    let (lo, hi) = match op {
        Some(BinaryOp::Lt) => (None, Some(c.sub(&one))),
        Some(BinaryOp::Le) => (None, Some(c)),
        Some(BinaryOp::Gt) => (Some(c.add(&one)), None),
        Some(BinaryOp::Ge) => (Some(c), None),
        Some(BinaryOp::Eq) => (Some(c.clone()), Some(c)),
        Some(
            BinaryOp::Ne
            | BinaryOp::Add
            | BinaryOp::Sub
            | BinaryOp::Mul
            | BinaryOp::Div
            | BinaryOp::Mod
            | BinaryOp::In
            | BinaryOp::NotIn
            | BinaryOp::And
            | BinaryOp::Or
            | BinaryOp::Implies,
        )
        | None => (None, None),
    };
    Ok(Bounds { lo, hi })
}

/// The comparison that says the same with its sides swapped, when there is one.
fn mirrored(op: BinaryOp) -> Option<BinaryOp> {
    match op {
        BinaryOp::Lt => Some(BinaryOp::Gt),
        BinaryOp::Le => Some(BinaryOp::Ge),
        BinaryOp::Gt => Some(BinaryOp::Lt),
        BinaryOp::Ge => Some(BinaryOp::Le),
        BinaryOp::Eq => Some(BinaryOp::Eq),
        BinaryOp::Ne
        | BinaryOp::Add
        | BinaryOp::Sub
        | BinaryOp::Mul
        | BinaryOp::Div
        | BinaryOp::Mod
        | BinaryOp::In
        | BinaryOp::NotIn
        | BinaryOp::And
        | BinaryOp::Or
        | BinaryOp::Implies => None,
    }
}

/// How many minus signs lead the expression.
fn negations(e: &Expr) -> u32 {
    let (mut e, mut count) = (e, 0);
    while let ExprKind::Unary {
        op: UnaryOp::Neg,
        operand,
    } = &e.kind
    {
        (e, count) = (operand, count + 1);
    }
    count
}

/// Sorted integer literals appearing anywhere in the source, negated literals included.
fn literals(program: &Program) -> Vec<Int> {
    let refinements = program.types.iter().filter_map(|d| match d {
        TypeDecl::Refine(refine) => Some(&refine.pred),
        TypeDecl::Record(_) | TypeDecl::Sum(_) => None,
    });
    let mut roots: Vec<&Expr> = refinements.collect();
    roots.extend(program.examples.iter().map(|x| &x.expr));
    for f in &program.functions {
        roots.extend(f.clauses.iter().map(|c| &c.expr));
        roots.extend(f.body.exprs());
    }
    let found: BTreeSet<Int> = roots
        .into_iter()
        .flat_map(Expr::walk)
        .filter_map(constant)
        .collect();
    found.into_iter().collect()
}

// ---- combining candidates ----

/// Combines pools in diagonal order of positions, so every slot varies early and none
/// starves: all combinations whose positions add up to 0, then to 1 and so on, each group
/// with the leftmost position smallest first. At most `limit` combinations.
///
/// `frames` counts the frames the caller has in use, see `FRAME_LIMIT`. Walking the positions
/// costs one frame per pool, two frames below the caller.
fn mix(pools: &[&[Value]], limit: usize, frames: u32) -> Result<Vec<Vec<Value>>, Failure> {
    if pools.iter().any(|p| p.is_empty()) {
        reach(frames + 2)?;
        return Ok(Vec::new());
    }
    reach(u32::try_from(pools.len()).map_or(u32::MAX, |n| n.saturating_add(frames + 2)))?;
    // room[k] is how far the positions of the slots from k on can add up.
    let mut room = vec![0; pools.len() + 1];
    for (k, pool) in pools.iter().enumerate().rev() {
        room[k] = room[k + 1] + pool.len() - 1;
    }
    let mut out = Vec::new();
    let mut picked = Vec::with_capacity(pools.len());
    for total in 0..=room[0] {
        if out.len() >= limit {
            break;
        }
        splits(pools, &room, total, limit, &mut picked, &mut out);
    }
    Ok(out)
}

/// Appends every combination that extends `picked` with positions adding up to `total`, in
/// lexicographic order of positions, until `out` holds `limit` combinations.
fn splits(
    pools: &[&[Value]],
    room: &[usize],
    total: usize,
    limit: usize,
    picked: &mut Vec<Value>,
    out: &mut Vec<Vec<Value>>,
) {
    let k = picked.len();
    let Some(pool) = pools.get(k) else {
        if out.len() < limit {
            out.push(picked.clone());
        }
        return;
    };
    // Positions that leave the later slots more than they can take lead nowhere.
    let first = total.saturating_sub(room[k + 1]);
    for i in first..=total.min(pool.len() - 1) {
        if out.len() >= limit {
            return;
        }
        picked.push(pool[i].clone());
        splits(pools, room, total - i, limit, picked, out);
        picked.pop();
    }
}

/// Round robin over groups so later groups (longer lists, later variants) are not cut off.
/// At most `cap` values.
fn interleave<T>(groups: Vec<Vec<T>>, cap: usize) -> Vec<T> {
    let mut groups: Vec<_> = groups.into_iter().map(Vec::into_iter).collect();
    let mut out = Vec::new();
    loop {
        let before = out.len();
        out.extend(groups.iter_mut().filter_map(Iterator::next));
        if out.len() == before || out.len() >= cap {
            out.truncate(cap);
            return out;
        }
    }
}

/// Every ordering of `items`, in lexicographic order of their positions.
fn permutations(items: &[Value]) -> Vec<Vec<Value>> {
    fn extend(
        items: &[Value],
        used: &mut [bool],
        current: &mut Vec<Value>,
        out: &mut Vec<Vec<Value>>,
    ) {
        if current.len() == items.len() {
            out.push(current.clone());
            return;
        }
        for i in 0..items.len() {
            if !used[i] {
                used[i] = true;
                current.push(items[i].clone());
                extend(items, used, current, out);
                current.pop();
                used[i] = false;
            }
        }
    }
    let mut out = Vec::new();
    extend(
        items,
        &mut vec![false; items.len()],
        &mut Vec::with_capacity(items.len()),
        &mut out,
    );
    out
}

/// The values without repeats, each where it first occurred.
fn distinct(values: impl IntoIterator<Item = Value>) -> Vec<Value> {
    let mut seen = HashSet::new();
    values
        .into_iter()
        .filter(|value| seen.insert(value.clone()))
        .collect()
}

fn slices(pools: &[Vec<Value>]) -> Vec<&[Value]> {
    pools.iter().map(Vec::as_slice).collect()
}

// ---- candidate values ----

/// Deterministic finite candidate values for every type in a program.
pub struct Gen<'p> {
    decls: HashMap<&'p str, &'p TypeDecl>,
    /// Sorted integer literals of the source.
    lits: Vec<Int>,
    /// Own instance, only used to order nested elements by their refinements.
    rt: Runtime<'p>,
}

impl<'p> Gen<'p> {
    pub fn new(program: &'p Program) -> Gen<'p> {
        Gen {
            decls: program.types.iter().map(|d| (&**d.name(), d)).collect(),
            lits: literals(program),
            rt: Runtime::new(program),
        }
    }

    /// Interval edges, small values, then source literals and their neighbours. The first
    /// `most` distinct ones inside the interval.
    fn ints(&self, lim: &Bounds, most: usize) -> Vec<Value> {
        let one = Int::from(1i64);
        let edges = [
            lim.lo.clone(),
            lim.lo.as_ref().map(|lo| lo.add(&one)),
            lim.hi.clone(),
            lim.hi.as_ref().map(|hi| hi.sub(&one)),
        ];
        let near = self.lits.iter().flat_map(|v| [v.add(&one), v.sub(&one)]);
        let wanted = (edges.into_iter().flatten())
            .chain([0i64, 1, -1, 2].map(Int::from))
            .chain(self.lits.iter().cloned())
            .chain(near)
            .chain([3i64, -2].map(Int::from));
        let mut fits = distinct(wanted.filter(|x| lim.holds(x)).map(Value::Int));
        fits.truncate(most);
        fits
    }

    /// The candidates for `ty` nested `depth` levels inside the type asked for. `lim` narrows
    /// an integer, and passes through refinements to their base. `frames` counts the
    /// frames in use where they are generated, see `FRAME_LIMIT`.
    fn pool(
        &mut self,
        ty: &Type,
        lim: Bounds,
        depth: usize,
        frames: u32,
    ) -> Result<Vec<Value>, Failure> {
        reach(frames)?;
        let cap = CAP / (depth + 1);
        if depth > MAX_DEPTH {
            return Ok(Vec::new());
        }
        let below = frames + 1;
        let decl = match ty {
            Type::Bool => return Ok(vec![Value::Bool(false), Value::Bool(true)]),
            Type::Int => {
                reach(below)?;
                return Ok(self.ints(&lim, INTS));
            }
            Type::List(elem) => return self.lists(elem, depth, frames),
            Type::Multiset(elem) => {
                // The pool of the list type, one frame deeper.
                let lists = self.lists(elem, depth, below)?;
                let counted = lists.iter().filter_map(|xs| match xs {
                    Value::List(xs) => Some(Value::Multiset(Multiset::of(xs).into())),
                    _ => None,
                });
                return Ok(counted.collect());
            }
            Type::Named(name) => self.decls.get(&**name).copied(),
            Type::Applied(..) => None,
        };
        // Looking up a declaration costs one frame.
        reach(below)?;
        Ok(match decl {
            Some(TypeDecl::Refine(refine)) => {
                let lim = lim.meet(bounds(&refine.pred, "self", below)?);
                self.pool(&refine.base, lim, depth, below)?
            }
            Some(TypeDecl::Record(record)) => {
                let pools = self.pools(record.fields.iter().map(|f| &f.ty), depth + 1, below)?;
                let names = || record.fields.iter().map(|f| f.name.clone());
                mix(&slices(&pools), cap, frames)?
                    .into_iter()
                    .map(|vs| Value::record(record.name.clone(), names().zip(vs).collect()))
                    .collect()
            }
            Some(TypeDecl::Sum(sum)) => {
                let mut groups = Vec::with_capacity(sum.variants.len());
                for v in &sum.variants {
                    let pools = self.pools(&v.payload, depth + 1, below)?;
                    let built = mix(&slices(&pools), cap, frames)?
                        .into_iter()
                        .map(|vs| Value::variant(sum.name.clone(), v.name.clone(), vs));
                    groups.push(built.collect());
                }
                interleave(groups, cap.max(sum.variants.len()))
            }
            None => Vec::new(),
        })
    }

    /// One unrestricted pool per type, all at the same depth.
    fn pools<'t>(
        &mut self,
        types: impl IntoIterator<Item = &'t Type>,
        depth: usize,
        frames: u32,
    ) -> Result<Vec<Vec<Value>>, Failure> {
        types
            .into_iter()
            .map(|ty| self.pool(ty, Bounds::default(), depth, frames))
            .collect()
    }

    /// The candidates for a list type at `depth`: lists of up to three of the leading element
    /// candidates at the outermost level and up to two below it, dealt out by length.
    fn lists(&mut self, elem: &Type, depth: usize, frames: u32) -> Result<Vec<Value>, Failure> {
        let cap = CAP / (depth + 1);
        let width = if depth == 0 { 4 } else { 3 };
        let mut elems = self.pool(elem, Bounds::default(), depth + 1, frames + 1)?;
        let mut reordered = false;
        if self.rt.refined(elem)? {
            let fitted = self.fitting(&elems, elem);
            reordered = fitted.iter().zip(&elems).take(width).any(|(a, b)| a != b);
            elems = fitted;
        }
        elems.truncate(width);
        let groups = (0..width).map(|n| {
            let group = mix(&vec![elems.as_slice(); n], cap, frames)?
                .into_iter()
                .map(Value::list);
            if !reordered || n > elems.len() {
                return Ok(group.collect());
            }
            // A refinement rejected some of the leading candidates, so accepted ones moved up.
            // The diagonal mix mostly repeats its first element, so each length the pool can
            // fill starts with every ordering of its first n elements. When the reorder
            // changes nothing, the candidates are exactly the ones generated without it.
            let orderings = permutations(&elems[..n]).into_iter().map(Value::list);
            let mut all = distinct(orderings.chain(group));
            all.truncate(cap);
            Ok(all)
        });
        Ok(interleave(groups.collect::<Result<_, Failure>>()?, cap))
    }

    /// Stable reorder that moves values a refinement inside `ty` rejects to the back.
    ///
    /// The reorder itself drops nothing. The caller then keeps the leading values, and a
    /// rejected value it cuts could only have made its whole list inadmissible. A value whose
    /// check faults or runs out of steps stays in front, so `probe` still admits every input
    /// through the runtime and still reports the fault.
    fn fitting(&mut self, values: &[Value], ty: &Type) -> Vec<Value> {
        let (mut kept, mut rejected) = (Vec::with_capacity(values.len()), Vec::new());
        for value in values {
            match self.rt.violation(value, ty) {
                Ok(Some(_)) => rejected.push(value.clone()),
                Ok(None) | Err(Failure::Fault(_) | Failure::Limit(_) | Failure::Resource) => {
                    kept.push(value.clone())
                }
            }
        }
        kept.append(&mut rejected);
        kept
    }

    /// The neighbours of the seeds: every input that differs from a seed by one change in
    /// one argument, dealt out round robin over the seeds and their arguments. `spans`
    /// narrows the arguments as in the normal pass.
    fn neighbours(
        &mut self,
        func: &Function,
        spans: &[Bounds],
        seeds: &[&[Value]],
    ) -> Result<Vec<Vec<Value>>, Failure> {
        let mut groups = Vec::new();
        for seed in seeds {
            for (i, (param, span)) in func.params.iter().zip(spans).enumerate() {
                let Some(old) = seed.get(i) else { continue };
                let near = distinct(self.near(old, &param.ty, span, 0, PROBE_FRAMES + 1)?);
                let changed = near.into_iter().filter(|new| new != old).map(|new| {
                    let mut args = seed.to_vec();
                    args[i] = new;
                    args
                });
                groups.push(changed.collect());
            }
        }
        Ok(interleave(groups, usize::MAX))
    }

    /// The values one change away from `value`, which has the type `ty` and sits `depth`
    /// levels inside an argument. `value` itself may be among them. `lim` narrows an
    /// integer, and `frames` counts as for `pool`.
    fn near(
        &mut self,
        value: &Value,
        ty: &Type,
        lim: &Bounds,
        depth: usize,
        frames: u32,
    ) -> Result<Vec<Value>, Failure> {
        reach(frames)?;
        if depth > NEAR_DEPTH {
            return Ok(Vec::new());
        }
        let makes = |change| CHANGES.contains(&change);
        let decl = match (ty, value) {
            (Type::Int, Value::Int(_)) if makes(Change::Number) => {
                return Ok(self.ints(lim, NEAR_INTS));
            }
            (Type::Bool, Value::Bool(_)) if makes(Change::Candidate) => {
                return Ok(vec![Value::Bool(false), Value::Bool(true)]);
            }
            (Type::List(elem), Value::List(xs)) => {
                let candidates = self.pool(elem, Bounds::default(), 0, frames)?;
                let mut groups = Vec::new();
                for change in CHANGES {
                    match change {
                        Change::Front => groups.push(
                            (candidates.iter())
                                .map(|c| Value::list([c].into_iter().chain(xs.iter()).cloned()))
                                .collect(),
                        ),
                        Change::Element => groups.extend((0..xs.len()).map(|at| {
                            let replaced = |c: &Value| {
                                let mut ys = xs.to_vec();
                                ys[at] = c.clone();
                                Value::list(ys)
                            };
                            candidates.iter().map(replaced).collect()
                        })),
                        Change::Number | Change::Candidate => {}
                    }
                }
                return Ok(interleave(groups, usize::MAX));
            }
            (Type::Named(name), _) => self.decls.get(&**name).copied(),
            (Type::Int | Type::Bool | Type::List(_) | Type::Multiset(_) | Type::Applied(..), _) => {
                None
            }
        };
        let (below, free) = (frames + 1, Bounds::default());
        let mut groups = Vec::new();
        match (decl, value) {
            (Some(TypeDecl::Refine(refine)), _) => {
                let lim = lim.clone().meet(bounds(&refine.pred, "self", below)?);
                return self.near(value, &refine.base, &lim, depth, below);
            }
            (Some(TypeDecl::Record(decl)), Value::Record(record)) => {
                for (at, field) in decl.fields.iter().enumerate() {
                    let Some((_, old)) = record.fields.get(at) else {
                        continue;
                    };
                    let changed = self.near(old, &field.ty, &free, depth + 1, below)?;
                    let rebuilt = changed.into_iter().map(|new| {
                        let mut fields = record.fields.clone();
                        fields[at].1 = new;
                        Value::record(record.type_name.clone(), fields)
                    });
                    groups.push(rebuilt.collect());
                }
            }
            (Some(TypeDecl::Sum(sum)), Value::Variant(variant)) => {
                let payload = sum.variants.iter().find(|v| v.name == variant.tag);
                let types = payload.map_or(&[][..], |v| v.payload.as_slice());
                for (at, (old, ty)) in variant.payload.iter().zip(types).enumerate() {
                    let changed = self.near(old, ty, &free, depth + 1, below)?;
                    let rebuilt = changed.into_iter().map(|new| {
                        let mut payload = variant.payload.clone();
                        payload[at] = new;
                        Value::variant(variant.type_name.clone(), variant.tag.clone(), payload)
                    });
                    groups.push(rebuilt.collect());
                }
                if makes(Change::Candidate) {
                    groups.push(self.pool(ty, free, 0, frames)?);
                }
            }
            (Some(TypeDecl::Record(_) | TypeDecl::Sum(_)) | None, _) => {}
        }
        Ok(interleave(groups, usize::MAX))
    }
}

// ---- running one function ----

/// How one run of a function on one input ended.
enum Run {
    /// The parameter types or preconditions rejected the input.
    Inadmissible,
    Passed(Value),
    /// A definite failure, while checking the input restrictions or after they admitted it.
    Failed {
        admitted: bool,
        diagnostic: Diagnostic,
    },
    /// A resource limit ended the run, at the same two places.
    Limited {
        admitted: bool,
    },
}

/// Checks that the input is admitted and, when it is, calls the function on it.
fn run(rt: &mut Runtime, name: &str, args: &[Value]) -> Run {
    let (admitted, failure) = match rt.admitted(name, args) {
        Ok(false) => return Run::Inadmissible,
        Ok(true) => match rt.call(name, args) {
            Ok(value) => return Run::Passed(value),
            Err(failure) => (true, failure),
        },
        Err(failure) => (false, failure),
    };
    match failure {
        Failure::Fault(diagnostic) => Run::Failed {
            admitted,
            diagnostic,
        },
        Failure::Limit(_) | Failure::Resource => Run::Limited { admitted },
    }
}

/// The rows of one function: those of its body, then those of the bodies under its rows,
/// outer before inner.
struct Rows {
    /// Where every row stands. The rows of one body follow each other.
    spans: Vec<Span>,
    /// The bodies, each after the body its row belongs to.
    bodies: Vec<Nest>,
}

/// One body of a function.
struct Nest {
    /// The row the body stands under. The body of the function stands under none.
    under: Option<Span>,
    rows: Range<usize>,
}

impl Rows {
    fn of(func: &Function) -> Rows {
        let mut rows = Rows {
            spans: Vec::new(),
            bodies: Vec::new(),
        };
        rows.add(&func.body, None);
        rows
    }

    fn add(&mut self, body: &Body, under: Option<Span>) {
        let parts: Vec<(Span, &RowResult)> = match body {
            Body::When(rows) => rows.iter().map(|r| (r.span, &r.result)).collect(),
            Body::Match { rows, .. } => rows.iter().map(|r| (r.span, &r.result)).collect(),
        };
        let first = self.spans.len();
        self.spans.extend(parts.iter().map(|(span, _)| *span));
        self.bodies.push(Nest {
            under,
            rows: first..self.spans.len(),
        });
        for (span, result) in parts {
            if let RowResult::Body { body, .. } = result {
                self.add(body, Some(span));
            }
        }
    }
}

/// What the later passes know about the inputs tried so far.
struct Trail {
    /// The rows of the function itself.
    rows: Rows,
    /// The admitted inputs that passed, in the order tried.
    passed: Vec<Vec<Value>>,
    /// Per row an input took, the positions in `passed` of the inputs that took it, in the
    /// order tried. An input takes a row when its call or a call below it chooses the row, so
    /// the rows of called functions are here too.
    took: HashMap<Span, Vec<usize>>,
    /// The rows in `took`, in the order they were first taken.
    reached: Vec<Span>,
    /// Every input tried.
    tried: HashSet<Vec<Value>>,
}

impl Trail {
    fn new(func: &Function) -> Trail {
        Trail {
            rows: Rows::of(func),
            took: HashMap::new(),
            reached: Vec::new(),
            passed: Vec::new(),
            tried: HashSet::new(),
        }
    }

    /// Keeps an admitted input that passed, with the rows its run chose.
    fn keep(&mut self, chosen: &[Span], args: &[Value]) {
        let at = self.passed.len();
        for span in chosen {
            let took = self.took.entry(*span).or_default();
            if took.is_empty() {
                self.reached.push(*span);
            }
            if took.last() != Some(&at) {
                took.push(at);
            }
        }
        self.passed.push(args.to_vec());
    }

    /// How many rows of the body no input took.
    fn open(&self, nest: &Nest) -> usize {
        let rows = self.rows.spans[nest.rows.clone()].iter();
        rows.filter(|row| !self.took.contains_key(row)).count()
    }

    /// The seeds for the second pass of a body: inputs that took each of its rows, then
    /// inputs that took the row above it. Every row brings its own, so a row few inputs
    /// take is not crowded out.
    fn seeds(&self, nest: &Nest) -> Vec<&[Value]> {
        let rows = self.rows.spans[nest.rows.clone()].iter();
        self.seeds_of(rows.chain(&nest.under), SEEDS_PER_ROW)
    }

    /// Whether an input took a row of another function.
    fn calls(&self) -> bool {
        (self.reached.iter()).any(|row| !self.rows.spans.contains(row))
    }

    /// Up to `most` of the inputs that took each row, without repeats.
    fn seeds_of<'r>(&self, rows: impl Iterator<Item = &'r Span>, most: usize) -> Vec<&[Value]> {
        let mut picked = Vec::new();
        for took in rows.filter_map(|row| self.took.get(row)) {
            for at in pick(took, &self.passed, most) {
                if !picked.contains(&at) {
                    picked.push(at);
                }
            }
        }
        (picked.into_iter())
            .map(|at| self.passed[at].as_slice())
            .collect()
    }

    fn untaken(&self) -> Option<Untaken> {
        let rows = self.rows.spans.iter();
        let mut lines: Vec<u32> = rows
            .filter(|row| !self.took.contains_key(row))
            .map(|row| row.line)
            .collect();
        lines.sort_unstable();
        (!lines.is_empty()).then_some(Untaken {
            rows: self.rows.spans.len(),
            lines,
        })
    }
}

/// Up to `most` of the inputs that took one row, as positions in `passed`. For each
/// argument the first input with each value of it, dealt out round robin over the
/// arguments, so the seeds differ in every argument and not only in the last.
fn pick(took: &[usize], passed: &[Vec<Value>], most: usize) -> Vec<usize> {
    if took.len() <= most {
        return took.to_vec();
    }
    let width = passed.first().map_or(0, Vec::len);
    let firsts = (0..width).map(|arg| {
        let mut seen = HashSet::new();
        let fresh = took.iter().filter(|at| seen.insert(&passed[**at][arg]));
        fresh.copied().collect()
    });
    let mut picked = Vec::with_capacity(most);
    for at in interleave(firsts.collect(), usize::MAX) {
        if picked.len() < most && !picked.contains(&at) {
            picked.push(at);
        }
    }
    picked
}

/// The search of one function: the counts of its report and what the later passes keep.
struct Search<'a, 'p, R, P> {
    rt: &'a mut Runtime<'p>,
    func: &'a Function,
    /// Runs one input, as `run` does.
    run: R,
    /// Sees every admitted input that passed, with the result of the call.
    passed: P,
    tried: usize,
    admitted: usize,
    limited: usize,
    flaky: usize,
    /// Kept when later passes may follow.
    trail: Option<Trail>,
    /// Whether the normal pass is over.
    second: bool,
}

impl<'p, R, P> Search<'_, 'p, R, P>
where
    R: FnMut(&mut Runtime<'p>, &str, &[Value]) -> Run,
    P: FnMut(&[Value], &Value),
{
    /// Runs one input and counts it. A failure counts as a counterexample only after it
    /// replayed twice with the same diagnostic, and then its detail comes back.
    fn attempt(&mut self, args: Vec<Value>) -> Option<String> {
        self.tried += 1;
        let name = &*self.func.name;
        let mut found = None;
        match (self.run)(self.rt, name, &args) {
            Run::Inadmissible => {}
            Run::Passed(value) => {
                self.admitted += 1;
                (self.passed)(&args, &value);
                if let Some(trail) = &mut self.trail {
                    trail.keep(self.rt.rows_chosen(), &args);
                }
            }
            // The normal pass alone found the function checked, and an input beyond it
            // that ends in a limit says nothing against that. It counts as tried only.
            Run::Limited { .. } if self.second => {}
            Run::Limited { admitted } => {
                self.admitted += usize::from(admitted);
                self.limited += 1;
            }
            Run::Failed {
                admitted,
                diagnostic,
            } => {
                self.admitted += usize::from(admitted);
                let mut replays = || {
                    matches!(
                        (self.run)(self.rt, name, &args),
                        Run::Failed { diagnostic: again, .. } if again == diagnostic
                    )
                };
                if replays() && replays() {
                    // The message leads with the failing invocation and ends with the calls
                    // from the function.
                    found = Some(format!(
                        "failure replayed at line {} [{}]: {}",
                        diagnostic.span.line, diagnostic.category, diagnostic.message
                    ));
                } else {
                    self.flaky += 1;
                }
            }
        }
        if let Some(trail) = &mut self.trail {
            trail.tried.insert(args);
        }
        found
    }

    /// The normal pass over `pools` and, when the trail is kept and the normal pass alone
    /// leaves the function checked, the later passes. Returns the detail of a counterexample.
    fn passes(
        &mut self,
        candidates: &mut Gen<'p>,
        spans: &[Bounds],
        pools: &[Vec<Value>],
        bound: usize,
    ) -> Result<Option<String>, Failure> {
        for args in mix(&slices(pools), bound, PROBE_FRAMES)? {
            if let Some(detail) = self.attempt(args) {
                return Ok(Some(detail));
            }
        }
        if self.admitted == 0 || self.limited > 0 || self.flaky > 0 {
            return Ok(None);
        }
        self.second = true;
        let bodies = (self.trail.as_ref()).map_or(0, |trail| trail.rows.bodies.len());
        for body in 0..bodies {
            if let Some(detail) = self.second_pass(candidates, spans, body, bound) {
                return Ok(Some(detail));
            }
        }
        Ok(self.third_pass(candidates, spans, bound))
    }

    /// The third pass, with up to `bound` inputs not tried before, for a function whose inputs
    /// took rows of other functions. The seeds are the first input that took each row, newest
    /// row first, and only once those lead to no new row up to `SEEDS_PER_ROW` for each. The
    /// first inputs alone get further within the bound where many rows follow each other, and
    /// the others lead on where the first input of a row is too plain.
    fn third_pass(
        &mut self,
        candidates: &mut Gen<'p>,
        spans: &[Bounds],
        bound: usize,
    ) -> Option<String> {
        let (mut left, mut most) = (bound, 1);
        loop {
            let trail = self.trail.as_ref().filter(|trail| trail.calls())?;
            let known = trail.reached.len();
            let seeds = trail.seeds_of(trail.reached.iter().rev(), most);
            // As in the second pass, the frame limit only ends this pass.
            let neighbours = candidates.neighbours(self.func, spans, &seeds).ok()?;
            let mut further = false;
            for args in neighbours {
                if self.trail.as_ref()?.tried.contains(&args) {
                    continue;
                }
                if left == 0 {
                    return None;
                }
                left -= 1;
                if let Some(detail) = self.attempt(args) {
                    return Some(detail);
                }
                further = self.trail.as_ref()?.reached.len() > known;
                if further {
                    break;
                }
            }
            most = match (further, most) {
                (true, _) => 1,
                (false, 1) => SEEDS_PER_ROW,
                (false, _) => return None,
            };
        }
    }

    /// The second pass of one body, with up to `bound` inputs not tried before. A body under
    /// a row always gets it, once an input took that row. The body of the function gets it
    /// only while one of its rows is not taken. Whenever an input takes a row of the body
    /// for the first time, the seeds are picked again.
    fn second_pass(
        &mut self,
        candidates: &mut Gen<'p>,
        spans: &[Bounds],
        body: usize,
        bound: usize,
    ) -> Option<String> {
        let mut left = bound;
        while left > 0 {
            let trail = self.trail.as_ref()?;
            let nest = &trail.rows.bodies[body];
            let open = trail.open(nest);
            let wanted = match nest.under {
                Some(row) => trail.took.contains_key(&row),
                None => open > 0,
            };
            if !wanted {
                return None;
            }
            // Generating a neighbour can only end in the frame limit. The normal pass alone
            // found the function checked, so the pass of this body ends there.
            let neighbours = (candidates.neighbours(self.func, spans, &trail.seeds(nest))).ok()?;
            let mut reseed = false;
            for args in neighbours {
                if left == 0 || reseed {
                    break;
                }
                if (self.trail.as_ref()).is_some_and(|trail| trail.tried.contains(&args)) {
                    continue;
                }
                left -= 1;
                if let Some(detail) = self.attempt(args) {
                    return Some(detail);
                }
                let trail = self.trail.as_ref()?;
                reseed = trail.open(&trail.rows.bodies[body]) < open;
            }
            if !reseed {
                return None;
            }
        }
        None
    }
}

/// Runs up to `bound` generated inputs against one function, and with `Passes::All` up to
/// `bound` more per body and for the rows of called functions. `passed` sees every admitted input that passed, with the result
/// of the call.
pub fn probe<'p>(
    rt: &mut Runtime<'p>,
    candidates: &mut Gen<'p>,
    func: &Function,
    bound: usize,
    passes: Passes,
    passed: impl FnMut(&[Value], &Value),
) -> Result<Report, Failure> {
    probe_with(rt, candidates, func, bound, passes, run, passed)
}

/// `probe` with the run of one input passed in, so a test can stand in for it.
fn probe_with<'p>(
    rt: &mut Runtime<'p>,
    candidates: &mut Gen<'p>,
    func: &Function,
    bound: usize,
    passes: Passes,
    run: impl FnMut(&mut Runtime<'p>, &str, &[Value]) -> Run,
    passed: impl FnMut(&[Value], &Value),
) -> Result<Report, Failure> {
    let requires = || {
        func.clauses
            .iter()
            .filter(|c| c.kind == ClauseKind::Requires)
            .map(|c| &c.expr)
    };
    // What the preconditions alone say about each parameter, and the candidates inside that.
    let mut spans = Vec::with_capacity(func.params.len());
    let mut pools = Vec::with_capacity(func.params.len());
    for p in &func.params {
        let span = requires().try_fold(Bounds::default(), |span, r| {
            Ok::<_, Failure>(span.meet(bounds(r, &p.name, PROBE_FRAMES + 2)?))
        })?;
        pools.push(candidates.pool(&p.ty, span.clone(), 0, PROBE_FRAMES + 1)?);
        spans.push(span);
    }
    let report = |tried, admitted, status, detail| Report {
        function: func.name.clone(),
        tried,
        admitted,
        status,
        detail,
        untaken: None,
    };
    let unresolved = |tried, admitted, detail| report(tried, admitted, Verdict::Unresolved, detail);
    if requires().any(|r| matches!(r.kind, ExprKind::Bool(false))) {
        let detail = "a requires clause is always false".to_string();
        return Ok(unresolved(0, 0, detail));
    }
    let starved = || {
        (func.params.iter().zip(&spans).zip(&pools))
            .filter(|(_, pool)| pool.is_empty())
            .map(|((p, span), _)| (&*p.name, span))
    };
    if starved().next().is_some() {
        let crossed: Vec<&str> = starved()
            .filter(|(_, span)| span.crossed())
            .map(|(name, _)| name)
            .collect();
        let detail = if crossed.is_empty() {
            let names: Vec<&str> = starved().map(|(name, _)| name).collect();
            format!(
                "no candidate values could be generated for {}",
                names.join(", ")
            )
        } else {
            format!(
                "input restrictions give {} a lower bound above its upper bound",
                crossed.join(", ")
            )
        };
        return Ok(unresolved(0, 0, detail));
    }

    let mut search = Search {
        rt,
        func,
        run,
        passed,
        tried: 0,
        admitted: 0,
        limited: 0,
        flaky: 0,
        trail: (passes == Passes::All).then(|| Trail::new(func)),
        second: false,
    };
    search.rt.keep_rows(search.trail.is_some());
    let found = search.passes(candidates, &spans, &pools, bound);
    search.rt.keep_rows(false);
    let (tried, admitted, limited, flaky) =
        (search.tried, search.admitted, search.limited, search.flaky);
    Ok(if let Some(detail) = found? {
        report(tried, admitted, Verdict::Counterexample, detail)
    } else if limited > 0 && admitted == 0 {
        let detail = format!(
            "execution limit reached while checking input restrictions on {limited} of {tried} generated inputs"
        );
        unresolved(tried, 0, detail)
    } else if admitted == 0 {
        let detail = format!("none of {tried} generated inputs satisfied the input restrictions");
        unresolved(tried, 0, detail)
    } else if flaky > 0 {
        let detail = format!("a failure did not replay on {flaky} inputs");
        unresolved(tried, admitted, detail)
    } else if limited > 0 {
        let detail = format!("execution limit reached on {limited} of {tried} generated inputs");
        unresolved(tried, admitted, detail)
    } else {
        let detail = format!("{admitted} admitted inputs passed out of {tried} generated");
        Report {
            untaken: search.trail.as_ref().and_then(Trail::untaken),
            ..report(tried, admitted, Verdict::Checked, detail)
        }
    })
}

/// Runs up to `bound` generated inputs against every function, helpers included, and
/// reports one result each, in declaration order. `passes` says whether the later
/// passes run too.
pub fn explore(program: &Program, bound: usize, passes: Passes) -> Result<Vec<Report>, Failure> {
    let mut rt = Runtime::new(program);
    let mut candidates = Gen::new(program);
    program
        .functions
        .iter()
        .map(|func| probe(&mut rt, &mut candidates, func, bound, passes, |_, _| {}))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{checker, parser};

    /// Fixed here, so that a new default does not move what these tests plant.
    const BOUND: usize = 250;
    const SHIFT_REST: &str = include_str!("../examples/stress/shift_rest.rule");
    const CANAL_LOCK: &str = include_str!("../examples/stress/canal_lock.rule");
    const THERMOSTAT_COPY: &str = include_str!("../examples/variants/01_thermostat.rule");
    /// The same gap in a helper and in a body under a row of `main`.
    const NESTED: &str = include_str!("../tests/golden/cases/t.reach.nested/stdin");
    const UNTAKEN: &str = include_str!("../tests/golden/cases/t.reach.untaken/stdin");
    const BUDGET: &str = include_str!("../tests/golden/cases/t.reach.budget/stdin");
    /// A gap under a row that only inputs late in the normal pass take.
    const RARE_ROW: &str = "fn main(a: Int, b: Int, c: Int) -> Int\n  \
        when a < 7 or b < 7 => 0\n  \
        when a >= 7 and b >= 7 =>\n    \
        when c < 77 => 1\n    \
        when c > 77 => 2\n";

    fn program(source: &str) -> Program {
        let program = parser::parse(source).expect("the source parses");
        checker::check(&program).expect("the source checks");
        program
    }

    fn ints(ns: &[i64]) -> Value {
        Value::list(ns.iter().map(|n| Value::Int(Int::from(*n))))
    }

    fn function<'p>(program: &'p Program, name: &str) -> &'p Function {
        (program.functions.iter())
            .find(|f| &*f.name == name)
            .expect("the function exists")
    }

    /// Probes one function at the fixed bound. Returns the report and every admitted input
    /// that passed, with its result, in the order tried.
    fn searched(source: &str, name: &str, passes: Passes) -> (Report, Vec<(Vec<Value>, Value)>) {
        let program = program(source);
        let mut found = Vec::new();
        let report = probe(
            &mut Runtime::new(&program),
            &mut Gen::new(&program),
            function(&program, name),
            BOUND,
            passes,
            |args, result| found.push((args.to_vec(), result.clone())),
        );
        (report.expect("the probe finishes"), found)
    }

    /// The normal pass over one function at the fixed bound: the report and the result of
    /// every admitted input that passed.
    fn outcomes(source: &str, name: &str) -> (Report, HashMap<Vec<Value>, Value>) {
        let (report, found) = searched(source, name, Passes::Normal);
        (report, found.into_iter().collect())
    }

    /// The neighbours of one input of `main`, each shown as its arguments.
    fn neighbours_of(source: &str, seed: &[Value]) -> Vec<String> {
        let program = program(source);
        let main = function(&program, "main");
        let spans = vec![Bounds::default(); main.params.len()];
        let near = Gen::new(&program)
            .neighbours(main, &spans, &[seed])
            .expect("the neighbours are generated");
        let shown = |args: Vec<Value>| {
            let args: Vec<String> = args.iter().map(Value::to_string).collect();
            args.join(" | ")
        };
        near.into_iter().map(shown).collect()
    }

    /// The pair of positions a `Clash` verdict names.
    fn clash_at(result: &Value) -> Option<(usize, usize)> {
        match result {
            Value::Variant(v) if &*v.tag == "Clash" => match v.payload.as_slice() {
                [Value::Int(i), Value::Int(j)] => i.to_usize().zip(j.to_usize()),
                _ => None,
            },
            _ => None,
        }
    }

    /// Some admitted list of pairwise distinct shifts clashes at a later pair, so the earlier
    /// pair was checked and clean, and some admitted input is rested.
    fn assert_deep_clash(outcomes: &HashMap<Vec<Value>, Value>) {
        let distinct_shifts = |args: &[Value]| match args.first() {
            Some(Value::List(xs)) => distinct(xs.iter().cloned()).len() == xs.len(),
            _ => false,
        };
        assert!(
            outcomes.iter().any(|(args, result)| {
                matches!(clash_at(result), Some((0, 2) | (1, 2))) && distinct_shifts(args)
            }),
            "no admitted input of distinct shifts clashed after a clean earlier pair"
        );
        assert!(
            (outcomes.values()).any(|r| matches!(r, Value::Variant(v) if &*v.tag == "Rested")),
            "no admitted input was rested"
        );
    }

    #[test]
    fn reordering_a_short_element_pool_repeats_no_candidate() {
        // Bit generates 0 then 1 and rejects 0, so the reorder applies to a pool of two elements.
        let program = program(
            "type Bit = Int where self >= 0 and self <= 1 and self != 0\n\
             fn main(xs: List<Bit>) -> Int\n  when true => 0\nexample main([]) == 0\n",
        );
        let bits = Type::list_of(Type::Named("Bit".into()));
        let pool = Gen::new(&program)
            .pool(&bits, Bounds::default(), 0, PROBE_FRAMES + 1)
            .expect("the pool is generated");
        assert!(pool.contains(&ints(&[1, 0])), "{pool:?}");
        assert_eq!(distinct(pool.iter().cloned()).len(), pool.len(), "{pool:?}");
    }

    #[test]
    fn shift_main_admits_distinct_shifts_with_a_later_clash() {
        let (report, outcomes) = outcomes(SHIFT_REST, "main");
        assert_eq!(report.status, Verdict::Checked, "{}", report.detail);
        assert_eq!(report.tried, 30);
        assert!(report.admitted > 3, "admitted {}", report.admitted);
        assert_deep_clash(&outcomes);
    }

    #[test]
    fn shift_find_admits_valid_cursors_and_a_later_clash() {
        let (report, outcomes) = outcomes(SHIFT_REST, "find");
        assert_eq!(report.status, Verdict::Checked, "{}", report.detail);
        assert_eq!(report.tried, BOUND);
        assert!(report.admitted > 1, "admitted {}", report.admitted);
        assert_deep_clash(&outcomes);
    }

    #[test]
    fn canal_main_covers_every_valid_state_and_command() {
        let (report, outcomes) = outcomes(CANAL_LOCK, "main");
        assert_eq!(report.status, Verdict::Checked, "{}", report.detail);
        assert_eq!((report.admitted, report.tried), (20, 40));
        assert_eq!(outcomes.len(), 20);
    }

    #[test]
    fn only_the_second_pass_finds_a_gap_under_a_row() {
        // The helper holds the gap in its own rows, and the normal pass finds it there.
        let (helper, _) = searched(NESTED, "fee", Passes::Normal);
        assert_eq!(helper.status, Verdict::Counterexample, "{}", helper.detail);
        let (normal, passed) = searched(NESTED, "main", Passes::Normal);
        assert_eq!(normal.status, Verdict::Checked, "{}", normal.detail);
        assert_eq!(normal.tried, BOUND);
        // The normal pass takes every row of `main`: the two without a body, and for a
        // guest a stay within the free time, one below 24 hours and one above.
        let day = Value::Int(Int::from(24i64));
        let row = |args: &[Value]| match &args[0] {
            Value::Variant(car) if &*car.tag == "Resident" => 0,
            Value::Variant(car) if &*car.tag == "Staff" => 1,
            _ if args[1] <= args[2] => 2,
            _ if args[1] < day => 3,
            _ => 4,
        };
        let taken: BTreeSet<usize> = passed.iter().map(|(args, _)| row(args)).collect();
        assert_eq!(taken, (0..5).collect());
        // No row is left to reach, and the body under the row for a guest still gets a pass.
        let (both, _) = searched(NESTED, "main", Passes::All);
        assert_eq!(both.status, Verdict::Counterexample, "{}", both.detail);
        assert!(both.tried > BOUND, "tried {}", both.tried);
        let gap = "main(Guest, 24, 0, 0, 0): no row matches";
        assert!(both.detail.contains(gap), "{}", both.detail);
    }

    /// The guarantee breaks only where a call grants a renewal, which takes a held lease and
    /// its own holder and token. The function has one row, so the second pass skips it.
    #[test]
    fn only_the_third_pass_follows_the_rows_of_called_functions() {
        let source = include_str!("../examples/real/wrong/lease_renewal.rule");
        let status = |passes| searched(source, "never_shortened", passes).0.status;
        assert_eq!(status(Passes::Normal), Verdict::Checked);
        assert_eq!(status(Passes::All), Verdict::Counterexample);
    }

    #[test]
    fn a_row_few_inputs_take_keeps_its_seeds() {
        // The first input that takes the second row is far from the first of all, and the
        // gap at c = 77 is one change away from the inputs that take it only.
        let (normal, passed) = searched(RARE_ROW, "main", Passes::Normal);
        assert_eq!(normal.status, Verdict::Checked, "{}", normal.detail);
        let seven = Value::Int(Int::from(7i64));
        let takes = |args: &[Value]| args[0] >= seven && args[1] >= seven;
        let first = passed.iter().position(|(args, _)| takes(args));
        assert!(first.is_some_and(|at| at >= 100), "{first:?}");
        let (both, _) = searched(RARE_ROW, "main", Passes::All);
        assert_eq!(both.status, Verdict::Counterexample, "{}", both.detail);
        assert!(both.detail.contains("main(7, 7, 77)"), "{}", both.detail);
    }

    #[test]
    fn a_row_the_normal_pass_misses_is_taken_and_not_reported() {
        let (normal, _) = searched(UNTAKEN, "main", Passes::Normal);
        let (both, passed) = searched(UNTAKEN, "main", Passes::All);
        assert_eq!(both.status, Verdict::Checked, "{}", both.detail);
        assert_eq!(both.untaken, None);
        assert!(both.admitted > normal.admitted);
        let heavy = Value::Int(Int::from(1000i64));
        assert!(!passed[..normal.admitted].iter().any(|(a, _)| a[0] >= heavy));
        assert!(passed[normal.admitted..].iter().any(|(a, _)| a[0] >= heavy));
    }

    #[test]
    fn a_limit_in_the_second_pass_leaves_a_checked_function_checked() {
        let (normal, _) = searched(BUDGET, "climb", Passes::Normal);
        assert_eq!(normal.status, Verdict::Checked, "{}", normal.detail);
        let (both, passed) = searched(BUDGET, "climb", Passes::All);
        assert_eq!(both.status, Verdict::Checked, "{}", both.detail);
        // Three inputs of the second pass ran out of steps: tried, and nothing else.
        assert_eq!(both.tried - both.admitted, 3);
        assert_eq!(passed.len(), both.admitted);
    }

    #[test]
    fn a_failure_of_the_second_pass_that_does_not_replay_is_no_counterexample() {
        let program = program(NESTED);
        // Stands in for `run`: an input fails the first time only.
        let mut failed = HashSet::new();
        let once = |rt: &mut Runtime<'_>, name: &str, args: &[Value]| match run(rt, name, args) {
            Run::Failed { .. } if !failed.insert(args.to_vec()) => Run::Passed(Value::Bool(true)),
            other => other,
        };
        let report = probe_with(
            &mut Runtime::new(&program),
            &mut Gen::new(&program),
            function(&program, "main"),
            BOUND,
            Passes::All,
            once,
            |_, _| {},
        )
        .expect("the probe finishes");
        assert_eq!(report.status, Verdict::Unresolved, "{}", report.detail);
        assert!(report.detail.starts_with("a failure did not replay on "));
        assert!(report.tried > BOUND, "tried {}", report.tried);
        assert_eq!(report.untaken, None);
    }

    #[test]
    fn the_same_search_twice_tries_the_same_inputs_in_the_same_order() {
        for (source, name) in [
            (NESTED, "main"),
            (UNTAKEN, "main"),
            (BUDGET, "climb"),
            (RARE_ROW, "main"),
            (THERMOSTAT_COPY, "main"),
        ] {
            let first = searched(source, name, Passes::All);
            assert_eq!(first, searched(source, name, Passes::All), "{name}");
        }
    }

    #[test]
    fn a_neighbour_differs_from_its_seed_by_one_change() {
        let source = "type Mode = Off | On(Bool)\n\
             fn main(n: Int, on: Bool, xs: List<Bool>, m: Mode) -> Int\n  when true => 0\n";
        let on = Value::variant("Mode".into(), "On".into(), vec![Value::Bool(false)]);
        let seed = [
            Value::Int(Int::from(0i64)),
            Value::Bool(false),
            Value::list([Value::Bool(true)]),
            on,
        ];
        // One line per kind of `CHANGES`, dealt out over the arguments: a number, another
        // candidate of a Boolean or of a variant, a candidate in front of a list and one in
        // place of an element.
        let expected = [
            "1 | false | [true] | On(false)",
            "0 | true | [true] | On(false)",
            "0 | false | [false, true] | On(false)",
            "0 | false | [true] | Off",
            "-1 | false | [true] | On(false)",
            "0 | false | [false] | On(false)",
            "0 | false | [true] | On(true)",
            "2 | false | [true] | On(false)",
            "0 | false | [true, true] | On(false)",
            "3 | false | [true] | On(false)",
            "-2 | false | [true] | On(false)",
        ];
        assert_eq!(neighbours_of(source, &seed), expected);
        let kinds = [
            Change::Number,
            Change::Candidate,
            Change::Front,
            Change::Element,
        ];
        assert_eq!(CHANGES.as_slice(), kinds.as_slice());
    }

    #[test]
    fn an_integer_place_gets_the_wider_set_of_numbers() {
        let numbers: Vec<String> = (1..=40).map(|k| (k * 100).to_string()).collect();
        let source = format!(
            "fn main(n: Int) -> Int\n  when true => len([{}])\n",
            numbers.join(", ")
        );
        let near = neighbours_of(&source, &[Value::Int(Int::from(0i64))]);
        // Zero is the seed itself.
        assert_eq!(near.len(), NEAR_INTS - 1);
        assert_eq!(NEAR_INTS, 64);
        assert!(near.contains(&"4000".to_string()), "{near:?}");
    }

    #[test]
    fn a_place_changes_down_to_the_depth_limit_only() {
        let source = "type L4 = { n: Int }\n\
             type L3 = { n: Int, sub: L4 }\n\
             type L2 = { n: Int, sub: L3 }\n\
             type L1 = { n: Int, sub: L2 }\n\
             type L0 = { n: Int, sub: L1 }\n\
             fn main(x: L0) -> Int\n  when true => 0\n";
        // How many records enclose the first field that differs, the argument not counted.
        fn level(a: &Value, b: &Value) -> usize {
            match (a, b) {
                (Value::Record(a), Value::Record(b)) if a.fields[0] == b.fields[0] => {
                    1 + level(&a.fields[1].1, &b.fields[1].1)
                }
                _ => 0,
            }
        }
        let program = program(source);
        let main = function(&program, "main");
        let mut candidates = Gen::new(&program);
        let pool = candidates
            .pool(&main.params[0].ty, Bounds::default(), 0, PROBE_FRAMES + 1)
            .expect("the pool is generated");
        let seed = [pool[0].clone()];
        let near = candidates
            .neighbours(main, &[Bounds::default()], &[&seed])
            .expect("the neighbours are generated");
        let levels: BTreeSet<usize> = near.iter().map(|n| level(&seed[0], &n[0])).collect();
        // The field of the argument is one level inside it, so levels 0 to 2 are depths 1 to 3.
        assert_eq!(levels, (0..NEAR_DEPTH).collect());
        assert_eq!(NEAR_DEPTH, 3);
    }

    #[test]
    fn seeds_of_a_row_differ_in_every_argument() {
        // Twenty inputs took the row. Their first argument has four values and their second
        // seven, and the seeds bring the first input with each, turn by turn.
        let number = |n: usize| Value::Int(Int::from(i64::try_from(n).expect("a small number")));
        let passed: Vec<Vec<Value>> = (0..20)
            .map(|i| vec![number(i / 5), number(i % 7)])
            .collect();
        let took: Vec<usize> = (0..20).collect();
        assert_eq!(
            pick(&took, &passed, SEEDS_PER_ROW),
            [0, 5, 1, 10, 2, 15, 3, 4]
        );
        assert_eq!(SEEDS_PER_ROW, 8);
        assert_eq!(pick(&took[..8], &passed, SEEDS_PER_ROW), took[..8]);
    }
}
