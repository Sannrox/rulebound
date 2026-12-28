//! Runs three programs under a simulated host and visits every order of its steps.
//!
//! The programs decide, and the host reads, stores, calls others and crashes. Its duties are in
//! design/host.md. Each test first keeps them all and expects no broken guarantee in any order,
//! then leaves one out and expects a broken guarantee, so a passing run is not an empty one.
//!
//! A decision is one call of the built binary. Nothing is written to disk.

use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, VecDeque};
use std::process::Command;

/// The decisions of one program. The same question gets the same answer, so it is asked once.
struct Program {
    file: String,
    known: RefCell<HashMap<Vec<String>, String>>,
}

impl Program {
    fn new(name: &str) -> Program {
        Program {
            file: format!("{}/examples/unseen/{name}.rule", env!("CARGO_MANIFEST_DIR")),
            known: RefCell::default(),
        }
    }

    fn decide(&self, args: &[&str]) -> String {
        let key: Vec<String> = args.iter().map(|arg| arg.to_string()).collect();
        if let Some(answer) = self.known.borrow().get(&key) {
            return answer.clone();
        }
        let done = Command::new(env!("CARGO_BIN_EXE_rulebound"))
            .args(["run", &self.file])
            .args(args)
            .output()
            .expect("the binary starts");
        let errors = String::from_utf8_lossy(&done.stderr);
        assert!(done.status.success(), "{args:?} is refused: {errors}");
        let answer = String::from_utf8(done.stdout).expect("text");
        let answer = answer.trim_end().to_string();
        self.known.borrow_mut().insert(key, answer.clone());
        answer
    }
}

/// Visits every state that `steps` reaches, the nearest first. Fails with the first state that
/// `broken` objects to.
fn visit<S: Clone + Ord + std::fmt::Debug>(
    start: S,
    steps: impl Fn(&S) -> Vec<S>,
    broken: impl Fn(&S) -> Option<&'static str>,
) -> Result<(), String> {
    let mut seen = BTreeSet::from([start.clone()]);
    let mut open = VecDeque::from([start]);
    while let Some(state) = open.pop_front() {
        if let Some(why) = broken(&state) {
            return Err(format!("{why}: {state:?}"));
        }
        for next in steps(&state) {
            if seen.insert(next.clone()) {
                open.push_back(next);
            }
        }
    }
    Ok(())
}

/// The text between `before` and `after`, for the printed form of a value.
fn between<'a>(text: &'a str, before: &str, after: &str) -> &'a str {
    let from = text.find(before).expect("the value has the part") + before.len();
    let rest = &text[from..];
    &rest[..rest.rfind(after).expect("the value ends")]
}

fn version(record: &str) -> &str {
    let rest = &record[record.find("version = ").expect("a version") + 10..];
    &rest[..rest.find(',').expect("more fields")]
}

/// The number inside a variant such as `Own(3, 60)`, at `place`.
fn number(value: &str, place: usize) -> i64 {
    let inside = between(value, "(", ")");
    let part = inside.split(", ").nth(place).expect("the variant has it");
    part.parse().expect("a number")
}

#[derive(Clone, Copy, PartialEq)]
enum Host {
    Careful,
    /// Writes without comparing the stored version with the one it read.
    NoCompare,
    /// Answers or calls outside before the write is stored.
    ActsFirst,
    /// The receiver of an export takes any token.
    NoFence,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Server {
    Idle,
    Read(String),
    Stored,
    /// Only for a host that answers first: the customer knows and the write is still to come.
    Early(String, String),
    Told,
    Refused,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Shop {
    store: String,
    servers: Vec<Server>,
    /// Whether the customer of each server was promised a discount, which no crash takes back.
    promised: Vec<bool>,
    crashes: usize,
}

/// One coupon is left. Two customers ask, and one of them asks on two servers at once.
fn coupons(host: Host) -> Result<(), String> {
    let program = Program::new("07_coupon");
    let uses = [
        "Use { request = 1, customer = 1 }",
        "Use { request = 2, customer = 2 }",
        "Use { request = 1, customer = 1 }",
    ];
    let start = Shop {
        store: "Campaign { version = 0, limit = 1, open = true, uses = [] }".into(),
        servers: vec![Server::Idle; uses.len()],
        promised: vec![false; uses.len()],
        crashes: 2,
    };
    let steps = |shop: &Shop| {
        let mut out = Vec::new();
        for (i, server) in shop.servers.iter().enumerate() {
            let mut go = |server: Server, store: &str, promised: bool, crashes: usize| {
                let mut next = shop.clone();
                next.servers[i] = server;
                next.store = store.into();
                next.promised[i] |= promised;
                next.crashes = crashes;
                out.push(next);
            };
            let (store, crashes) = (shop.store.as_str(), shop.crashes);
            let write = |read: &str, after: &str| {
                if host == Host::NoCompare || version(store) == version(read) {
                    Some(after.to_string())
                } else {
                    None
                }
            };
            match server {
                Server::Idle => go(Server::Read(store.into()), store, false, crashes),
                Server::Read(read) => {
                    let decision = program.decide(&[read, uses[i]]);
                    if decision == "Granted" {
                        go(Server::Told, store, true, crashes);
                    } else if decision.starts_with("Refuse") {
                        go(Server::Refused, store, false, crashes);
                    } else {
                        let after = between(&decision, "Commit(", ")");
                        if host == Host::ActsFirst {
                            let early = Server::Early(read.clone(), after.into());
                            go(early, store, true, crashes);
                        } else if let Some(after) = write(read, after) {
                            go(Server::Stored, &after, false, crashes);
                        } else {
                            go(Server::Idle, store, false, crashes);
                        }
                    }
                }
                Server::Early(read, after) => match write(read, after) {
                    Some(after) => go(Server::Told, &after, true, crashes),
                    None => go(Server::Idle, store, false, crashes),
                },
                Server::Stored => go(Server::Told, store, true, crashes),
                Server::Told | Server::Refused => continue,
            }
            if crashes > 0 {
                go(Server::Idle, store, false, crashes - 1);
            }
        }
        out
    };
    visit(start, steps, |shop| {
        if shop.store.matches("Use {").count() > 1 {
            return Some("more discounts than the limit");
        }
        let done = |s: &Server| matches!(s, Server::Told | Server::Refused);
        let kept = |i: usize| !shop.promised[i] || shop.store.contains(uses[i]);
        if host != Host::ActsFirst && !(0..uses.len()).all(kept) {
            return Some("a promised discount is not stored");
        }
        if shop.servers.iter().all(done) {
            if !(0..uses.len()).all(kept) {
                return Some("a promised discount is not stored at the end");
            }
            if !shop.promised.contains(&true) {
                return Some("nobody got the coupon");
            }
        }
        None
    })
}

#[test]
fn a_coupon_is_never_given_twice_or_lost() {
    coupons(Host::Careful).expect("the guarantees hold");
    let lost = coupons(Host::NoCompare).expect_err("a blind write loses a discount");
    assert!(lost.contains("not stored"), "{lost}");
    let lost = coupons(Host::ActsFirst).expect_err("an early answer is not kept");
    assert!(lost.contains("not stored at the end"), "{lost}");
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Worker {
    Idle,
    /// Read the job and will send this command.
    Read(String, String),
    /// Decided on the job it read. The result is still to store, however late.
    Decided(String, String, String),
    Owns(i64),
    Exported(i64),
    Gone,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Night {
    store: String,
    workers: Vec<Worker>,
    now: i64,
    /// The tokens of the exports the receiver took, in order.
    exports: Vec<i64>,
    /// How often a worker stored the end of the job.
    finishes: usize,
    /// A worker was told something about its end that the stored job denies.
    misled: bool,
    /// Crashes and lost answers still to come.
    faults: usize,
}

/// Two workers claim one export job, renew or give up their claim, may stall past it at any point
/// and then go on.
fn exports(host: Host) -> Result<(), String> {
    let program = Program::new("08_job_lease");
    let start = Night {
        store: "Job { version = 0, token = 0, max_claims = 3, phase = Waiting }".into(),
        workers: vec![Worker::Idle; 2],
        now: 0,
        exports: Vec::new(),
        finishes: 0,
        misled: false,
        faults: 2,
    };
    let steps = |night: &Night| {
        let mut out = Vec::new();
        if night.now < 120 {
            let mut later = night.clone();
            later.now += 60;
            out.push(later);
        }
        for (i, worker) in night.workers.iter().enumerate() {
            let mut next = night.clone();
            match worker {
                Worker::Gone => continue,
                Worker::Idle => {
                    next.workers[i] = Worker::Read(night.store.clone(), format!("Claim({i})"));
                }
                Worker::Owns(token) => {
                    for command in ["Renew", "Fail"] {
                        let mut other = night.clone();
                        let command = format!("{command}({token})");
                        other.workers[i] = Worker::Read(night.store.clone(), command);
                        out.push(other);
                    }
                    let highest = night.exports.iter().max().copied().unwrap_or(0);
                    if *token >= highest || host == Host::NoFence {
                        next.exports.push(*token);
                        next.workers[i] = Worker::Exported(*token);
                    } else {
                        next.workers[i] = Worker::Gone;
                    }
                }
                Worker::Exported(token) => {
                    let command = format!("Finish({token}, {i})");
                    next.workers[i] = Worker::Read(night.store.clone(), command);
                }
                Worker::Read(read, command) => {
                    let step = program.decide(&[read, command, &night.now.to_string()]);
                    next.workers[i] = Worker::Decided(read.clone(), command.clone(), step);
                }
                Worker::Decided(read, command, step) => {
                    let job = between(step, "job = ", ", answer = ");
                    let answer = between(step, ", answer = ", " }");
                    // What the worker goes back to when it has to send the command again.
                    let again = match command.split_once('(') {
                        Some(("Claim", _)) => Worker::Idle,
                        Some(("Finish", _)) => Worker::Exported(number(command, 0)),
                        _ => Worker::Owns(number(command, 0)),
                    };
                    let writes = job != read;
                    let clash = host != Host::NoCompare && version(read) != version(&night.store);
                    if writes && clash {
                        next.workers[i] = again;
                    } else {
                        if writes {
                            next.store = job.into();
                            next.finishes += usize::from(command.starts_with("Finish"));
                        }
                        if night.faults > 0 {
                            // The write is stored and the worker never hears of it.
                            let mut deaf = next.clone();
                            deaf.workers[i] = again;
                            deaf.faults -= 1;
                            out.push(deaf);
                        }
                        if command.starts_with("Finish") {
                            let ended = job.contains(&format!("Done({}, ", number(command, 0)));
                            next.misled |= ended != (answer == "Accepted");
                        }
                        next.workers[i] = match answer {
                            a if a.starts_with("Own") => Worker::Owns(number(a, 0)),
                            a if a.starts_with("Busy") => Worker::Idle,
                            _ => Worker::Gone,
                        };
                    }
                }
            }
            out.push(next);
            if night.faults > 0 {
                let mut crashed = night.clone();
                crashed.workers[i] = Worker::Idle;
                crashed.faults -= 1;
                out.push(crashed);
            }
        }
        out
    };
    visit(start, steps, |night| {
        let token = |w: &Worker| match w {
            Worker::Owns(t) | Worker::Exported(t) => Some(*t),
            _ => None,
        };
        let held: Vec<i64> = night.workers.iter().filter_map(token).collect();
        if held.len() == 2 && held[0] == held[1] {
            return Some("two workers hold one token");
        }
        if night.store.contains("Done(") {
            let phase = between(&night.store, "phase = ", " }");
            if night.exports.last() != Some(&number(phase, 0)) {
                return Some("the last export is not the one that finished");
            }
        }
        if night.finishes > 1 {
            return Some("the job finished twice");
        }
        if night.misled {
            return Some("a worker is told the wrong end");
        }
        None
    })
}

#[test]
fn a_stalled_worker_never_overwrites_the_export() {
    exports(Host::Careful).expect("the guarantees hold");
    let twice = exports(Host::NoCompare).expect_err("a blind write hands out a token twice");
    assert!(twice.contains("two workers hold one token"), "{twice}");
    let late = exports(Host::NoFence).expect_err("a stalled worker exports last");
    assert!(late.contains("the last export"), "{late}");
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Clerk {
    /// About to read the order and decide, with this news.
    Hears(String),
    /// Read an order and got a new one with an action.
    Decided {
        read: String,
        news: String,
        order: String,
        action: String,
    },
    /// Stored this order and may act.
    Stored(String, String),
    /// Only for a host that calls first: the order still to store, and what the call brought.
    Called(String, String),
    Done(String),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Parcel {
    store: String,
    clerks: Vec<Clerk>,
    now: i64,
    /// When the carrier booked. Every entry costs money.
    booked: Vec<i64>,
    crashes: usize,
}

/// Every way an action can go at the carrier: the time, the bookings and the news after it.
fn carrier(parcel: &Parcel, order: &str, action: &str) -> Vec<(i64, Vec<i64>, String)> {
    let (now, booked) = (parcel.now, parcel.booked.clone());
    let nothing = || "Nothing".to_string();
    let mut ways = Vec::new();
    if action == "Book" {
        let last = order.matches("Attempt {").count() - 1;
        let mut more = booked.clone();
        more.push(now);
        ways.push((now, more.clone(), "Label(7)".to_string()));
        ways.push((now, more, nothing()));
        ways.push((now, booked.clone(), nothing()));
        ways.push((now, booked.clone(), format!("Refusal({last})")));
        ways.push((now, booked, format!("Rejection({last})")));
    } else if action == "Ask" {
        ways.push((now, booked.clone(), nothing()));
        if !booked.is_empty() {
            ways.push((now, booked.clone(), "Label(7)".to_string()));
        }
        // A booking may stay invisible for ten minutes.
        if booked.iter().all(|at| now < at + 600) {
            ways.push((now, booked, format!("NoLabel({now})")));
        }
    } else {
        ways.push((now.max(number(action, 0)), booked, nothing()));
    }
    ways
}

/// Clerks buy one label from a carrier that may refuse, stay silent or lose its answer.
fn labels(host: Host, clerks: usize, crashes: usize) -> Result<(), String> {
    let program = Program::new("09_label_booking");
    let start = Parcel {
        store: "Order { label = NoneYet, attempts = [] }".into(),
        clerks: vec![Clerk::Hears("Nothing".into()); clerks],
        now: 0,
        booked: Vec::new(),
        crashes,
    };
    let ends = |a: &str| a.starts_with("Use") || a == "GiveUp" || a == "Rework";
    // A booking leaves promptly after its stored time, so no clock moves while one is on its way.
    let booking = |clerk: &Clerk| match clerk {
        Clerk::Decided { action, .. } | Clerk::Stored(_, action) => action == "Book",
        _ => false,
    };
    let steps = |parcel: &Parcel| {
        let mut out = Vec::new();
        // Two clerks stop once a fourth attempt is stored, so three bookings are sent.
        if clerks > 1 && parcel.store.matches("Attempt {").count() > 3 {
            return out;
        }
        for (i, clerk) in parcel.clerks.iter().enumerate() {
            let turn = |clerk: Clerk| {
                let mut next = parcel.clone();
                next.clerks[i] = clerk;
                next
            };
            let calls = |order: &str, action: &str| {
                let mut ways = carrier(parcel, order, action);
                if parcel.clerks.iter().any(booking) {
                    ways.retain(|(now, ..)| *now == parcel.now);
                }
                ways
            };
            match clerk {
                Clerk::Done(_) => continue,
                Clerk::Hears(news) => {
                    let read = parcel.store.clone();
                    let step = program.decide(&[&read, news, &parcel.now.to_string()]);
                    out.push(turn(Clerk::Decided {
                        order: between(&step, "order = ", ", action = ").into(),
                        action: between(&step, ", action = ", " }").into(),
                        news: news.clone(),
                        read,
                    }));
                }
                Clerk::Decided { order, action, .. }
                    if host == Host::ActsFirst && !ends(action) =>
                {
                    for (now, booked, news) in calls(order, action) {
                        let mut next = turn(Clerk::Called(order.clone(), news));
                        (next.now, next.booked) = (now, booked);
                        out.push(next);
                    }
                }
                Clerk::Called(order, news) => {
                    let mut next = turn(Clerk::Hears(news.clone()));
                    next.store = order.clone();
                    out.push(next);
                }
                Clerk::Decided {
                    read,
                    news,
                    order,
                    action,
                } => {
                    let clash = host != Host::NoCompare && *read != parcel.store;
                    if order != read && clash {
                        out.push(turn(Clerk::Hears(news.clone())));
                    } else {
                        let mut next = turn(Clerk::Stored(order.clone(), action.clone()));
                        if order != read {
                            next.store = order.clone();
                        }
                        out.push(next);
                    }
                }
                Clerk::Stored(_, action) if ends(action) => {
                    out.push(turn(Clerk::Done(action.clone())));
                }
                Clerk::Stored(order, action) => {
                    for (now, booked, news) in calls(order, action) {
                        let mut next = turn(Clerk::Hears(news));
                        (next.now, next.booked) = (now, booked);
                        out.push(next);
                    }
                }
            }
            if parcel.crashes > 0 {
                let mut crashed = turn(Clerk::Hears("Nothing".into()));
                crashed.crashes -= 1;
                out.push(crashed);
            }
        }
        out
    };
    visit(start, steps, |parcel| {
        if parcel.booked.len() > 1 {
            return Some("two labels are paid for");
        }
        parcel.clerks.iter().find_map(|clerk| match clerk {
            Clerk::Done(end) if end.starts_with("Use") && end != "Use(7)" => {
                Some("a label is used that the carrier never gave")
            }
            Clerk::Done(end) if end.starts_with("Use") && parcel.booked.is_empty() => {
                Some("a label is used that nobody booked")
            }
            Clerk::Done(end) if !end.starts_with("Use") && !parcel.booked.is_empty() => {
                Some("a paid label is given up")
            }
            _ => None,
        })
    })
}

#[test]
fn a_label_is_never_paid_for_twice() {
    labels(Host::Careful, 1, 2).expect("the guarantees hold");
    labels(Host::Careful, 2, 0).expect("the guarantees hold for two clerks");
    let twice = labels(Host::ActsFirst, 1, 2).expect_err("a crash after an early call books again");
    assert!(twice.contains("two labels are paid for"), "{twice}");
    let twice = labels(Host::NoCompare, 2, 0).expect_err("a blind write books again");
    assert!(twice.contains("two labels are paid for"), "{twice}");
}
