# Rows 0.5 to 0.8 after the study (U2)

Written on 2026-12-27 for task U2 of the [0.5 plan](../roadmap/0.5-modules.md). **Decided by the agent on 2026-12-27 under the rule in the [decision index](README.md): 0.5 builds nothing and 0.8 is deferred. 0.6 is built as a host page and a simulated host, see its [plan](../roadmap/0.6-state.md). 0.7 is a rule for authors, see its [plan](../roadmap/0.7-effects.md).** The evidence is the [study of ten unseen programs](../design/unseen.md) and the [sketches](sketches/modules/build.py), which are generated from it.

| Row | Trigger met | Recommendation |
|---|---|---|
| 0.5 Modules, imports, generics | No. A form that exists today removes the copies | Build nothing. Show the form in the gallery |
| 0.6 State, transactions, recovery | The need is real, a new form is not shown | Write down what the host must do, and close the row with the programs that already prove the rest |
| 0.7 Capabilities, external failures | As for 0.6, on weaker evidence | A rule for authors: every effect is a variant `main` returns. Then a reading test |
| 0.8 Compilation performance | No | Deferred until a program is too slow |

## 0.5 Sharing definitions

The shared definitions of the study take 21 lines: 9 definitions of two claim programs and 4 of three pharmacy programs. Taking the copies out saves 23 of 743 lines. The domains were chosen so that this could happen. The lines are the smaller cost. The function `split` is in both claim files with different promises, and no command reports that.

`run` evaluates `main` only, but `main` can take a variant and pick the decision. So one file can serve several decisions of a domain today. The first draft of this record missed that, and the review found it.

| Option | New to learn | Lines, claims (111) | Lines, pharmacy (170) | One copy of each definition | A mistake in one decision |
|---|---|---|---|---|---|
| **A. One file per domain, `main` over a variant** | Nothing | 94 | 176 | Yes | Withholds every proof of the file |
| B. One file, and `run --entry NAME` | One option | 83 | 163 | Yes | As A |
| C. `use "file.rule"` | One declaration, a search rule for files, name clashes, cycles | 97 | 166 | Yes for what is shared. `split` stays copied, since a used file brings no `main` | Stays in its file |
| D. Separate files, as the study has them | Nothing | 111 | 170 | No | Stays in its file |
| E. Packages, visibility, type parameters | Several | Not sketched. No definition of the study differs only by a type | | | |

### A, recommended

```
type Ask = Single(Plan, Year, Cents) | Night(Plan, Year, List<Bill>)
type Reply = Shared(Split) | Settled(Run)

fn main(ask: Ask) -> Reply
  requires valid(ask)
  match ask
    Single(plan, year, bill) => Shared(split(plan, year, bill))
    Night(plan, year, bills) => Settled(settle(plan, year, bills))
```

- **Evidence.** [claims](sketches/modules/one-file/claims.rule) and [pharmacy](sketches/modules/one-file/pharmacy.rule) pass `check` and `test` and prove today. The guarantees stay on `split` and `settle`.
- **Cost.** `valid` repeats what each decision requires. The pharmacy file grows by 6 lines and renames two `Decision` types and two `right` functions.
- **The largest cost.** `prove` is all or nothing for a file. With one mistake planted in the refill decision, the pharmacy file proves none of its three decisions, where 04 and 05 prove as files of their own. The file proves in 3 to 4.5 seconds.
- **When to take another option.** B when hosts find the variant in the way. C when a domain grows so large that one mistake holding up all its proofs hurts. Either can be added later without breaking a program. No program shows either need today.

### C, if the owner wants separate files

```
use "claims_shared.rule"

type Bill = { claim: Int, amount: Cents }
```

- The path is relative to the file that holds the `use`. Every type and function of the used file is visible, except `main`. Its examples run when that file is checked, not here.
- A name defined twice is an error that names both places. No local definition wins silently. A file reached twice counts once, and a cycle is an error that shows the chain.
- `prove` proves the used definitions again in every program, so no result carries over between files.
- Reading stays inside the directory of the first file, after resolving links, and never works from stdin.
- **Evidence.** The [sketches](sketches/modules/use) flattened to one source each pass `check` and `test` and prove, all five.
- **Cost.** Grammar, a loader, errors that name a file, and a rule for reading files a reviewer did not name. It saves 18 lines over both domains, where A saves 11 and B saves 35.

## 0.6 State, transactions, recovery

The row's exit evidence is: crash, retry, race and recovery examples never apply an update twice, and stale writers are rejected. Three programs of the study state and prove this today over a record that is passed in and returned.

| Case | Proved in |
|---|---|
| Retry | `retry_is_granted` in 07, `finish_twice` in 08 |
| Race | `race_is_safe` in 07, for two servers that read the same record, through a `store` that compares versions |
| Stale writer | `old_worker_is_fenced` in 08, for the old token after any history of other commands |
| Crash | `restart_does_not_book` in 09, between storing and calling |

What stays outside is a host that writes only over the version it read, in one step, and stores before it acts. 10 of 21 comments say this in different words. A language with its own store would still have to trust that store.

- **Recommendation.** One page that states the host's part once, with 07 to 09 as its examples. No new form.
- **What this does not show.** No store and no host was run, so the exit evidence would be proofs about a model. If the owner wants a running store, the smallest one is a host program outside the language that runs a decision and replaces a file under a version check.

## 0.7 Capabilities and external failures

In 09 the outside service is data. What happened comes in as `News` and what to do goes out as `Action`, so its effects are variants in the result of `main`. That is a habit of the author and no rule. In 08 the worker's write of the export, and in 10 the saving of a live rate, are only comments, and a reader of the types would miss both.

- **Decision.** Every effect the host must perform is a variant or field `main` returns, in a type apart from the answers. The [plan of 0.7](../roadmap/0.7-effects.md) weighs it against a mark in the grammar, and a [reading test](sketches/effects/README.md) checks it.
- **Strongest argument against.** Nothing checks the rule. A program that leaves an effect in a comment, or whose contract says too little about it, proves all the same. A mark would not help, since a program performs no effects and the compiler cannot miss one.

## 0.8 Performance

`prove` takes 1 to 3 seconds a program of the study and `test` half a second at most. No program of the study was slow. A compiled form would be a second implementation of the meaning, to keep equal to the first for ever.

- **Decision.** Deferred, and 1.0 does not wait for it. Take it up again when a program that someone needs takes over a minute to prove.

## For the owner

Nothing here waits. All four decisions can be overturned in the [decision index](README.md), and none of them removes a later choice.

## Reuse decision

- Job: let two programs rely on one copy of a definition, and let a decision over shared state survive retries, races and crashes.
- Verdict: Reuse.
- Concept: a file is already the unit that shares definitions, a variant already picks between decisions, and `check`, `test` and `prove` already cover each function in it.
- Edge: storage, locking and calls stay with the host.
- Searched: the grammar, the runner's commands, the companions, which attach by name, the 0.4 scope record, the study. No loader or resolver exists in the crate.

## Prior art

Searched on 2026-12-27: neighboring projects for import and cycle handling, none of it for a source language, and the web for once-only includes, name clashes, relative paths and containment. Only documentation, issues and excerpts were read, no code. If C is chosen, the search is finished before it is built.

- Take for C: pattern only. Each file counts once, a clash is an error at the place of the `use`, and errors in a used file must not be hidden.
- Traps others met: a file reached by two spellings of its path counts twice, links and `..` leave the directory, and the parent of a bare file name is empty.

## Review

A fresh reviewer checked the study and this record on 2026-12-27 and reproduced the counts. It found that a `main` over a variant already shares a file, that one mistake withholds the proofs of the whole file, and that five sentences claimed more than programs 07, 08 and 10 prove. All are corrected above and in the study. The first draft recommended B.
