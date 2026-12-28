// Looks for a program that proves and still has a failing input. Evidence, not built by the crate.
//
// Paste it into `mod tests` of src/main.rs in a copy of the project that also holds examples/ and
// proofs/, build with `cargo test --release --no-run`, and run the test binary from that copy with
// BACKEND, FUZZ_SEED and FUZZ_SECS set and `proved_mutants --nocapture`. A find prints `UNSOUND?`
// with the source. The last line holds the totals. A program whose deep search stopped early, or
// that has a function without an admitted input, counts as not searched to the end.

    #[test]
    fn proved_mutants_have_no_counterexample() {
        let given = |name: &str| std::env::var(name).unwrap().parse::<u64>().unwrap();
        let (secs, mut state) = (given("FUZZ_SECS"), given("FUZZ_SEED"));
        let mut next = move |below: usize| {
            state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = state;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            ((z ^ (z >> 31)) % below as u64) as usize
        };
        let mut sources = Vec::new();
        for dir in ["examples", "examples/stress", "examples/unfamiliar", "examples/variants", "examples/unseen", "examples/unseen/variants"] {
            for f in std::fs::read_dir(dir).unwrap() {
                let p = f.unwrap().path();
                if p.extension().is_some_and(|e| e == "cl") {
                    let s = std::fs::read_to_string(p).unwrap();
                    sources.push(s.lines().filter(|l| !l.starts_with("example") && !l.trim_start().starts_with("//")).collect::<Vec<_>>().join("\n") + "\n");
                }
            }
        }
        sources.sort();
        let swaps: &[(&str, &[&str])] = &[
            ("<", &["<=", ">", ">=", "=="]), ("<=", &["<", ">=", "=="]), (">", &[">=", "<", "=="]), (">=", &[">", "<=", "=="]),
            ("==", &["!=", "<=", ">="]), ("!=", &["=="]), ("+", &["-", "*"]), ("-", &["+"]), ("*", &["+"]), ("/", &["%", "*"]), ("%", &["/"]),
            ("and", &["or", "implies"]), ("or", &["and"]), ("implies", &["and", "or"]), ("all", &["any"]), ("any", &["all"]),
            ("min", &["max"]), ("max", &["min"]), ("true", &["false"]), ("false", &["true"]), ("0", &["1", "2"]), ("1", &["0", "2"]), ("2", &["1", "3"]),
        ];
        let work = move || {
            let start = std::time::Instant::now();
            let (mut proved, mut open, mut refuted_early, mut withheld, mut partly, mut seen) = (0, 0, 0, 0, 0, std::collections::BTreeSet::new());
            while start.elapsed().as_secs() < secs {
                let base = &sources[next(sources.len())];
                // Words and operators between blanks and brackets.
                let mut at: Vec<(usize, usize, &str)> = Vec::new();
                for (from, _) in swaps {
                    for (i, _) in base.match_indices(from) {
                        let edge = |c: Option<char>| c.is_none_or(|c| " ()[]:,\n".contains(c));
                        if edge(base[..i].chars().next_back()) && edge(base[i + from.len()..].chars().next()) {
                            at.push((i, from.len(), from));
                        }
                    }
                }
                let clause = next(4) == 0;
                let mut source = base.clone();
                if clause {
                    // Drop one requires or ensures line.
                    let lines: Vec<&str> = base.lines().collect();
                    let picks: Vec<usize> = (0..lines.len()).filter(|&i| lines[i].starts_with("  requires") || lines[i].starts_with("  ensures")).collect();
                    if picks.is_empty() { continue; }
                    let drop = picks[next(picks.len())];
                    source = lines.iter().enumerate().filter(|(i, _)| *i != drop).map(|(_, l)| *l).collect::<Vec<_>>().join("\n") + "\n";
                } else {
                    let (i, len, from) = at[next(at.len())];
                    let to = swaps.iter().find(|(f, _)| *f == from).unwrap().1;
                    source.replace_range(i..i + len, to[next(to.len())]);
                }
                if !seen.insert(source.clone()) { continue; }
                let Ok(program) = parser::parse(&source) else { continue };
                if checker::check(&program).is_err() { continue; }
                // A mistake the quick search finds would hold the backend up for nothing. One in eight goes there all the same.
                if next(8) != 0 {
                    if let Ok(r) = search::explore(&program, 250, Passes::Normal) {
                        if r.iter().any(|r| r.status == Verdict::Counterexample) { refuted_early += 1; continue; }
                    }
                }
                let items = proof_items(&program);
                if !items.iter().all(|i| i.kind == Kind::Proved) { open += 1; continue; }
                // `prove` withholds a proof that its own search does not vouch for.
                let quick = search::explore(&program, DEFAULT_BOUND, Passes::Normal).unwrap_or_default();
                let vouched = vouch(items, &program.functions, &quick);
                if !vouched.iter().all(|i| i.kind == Kind::Proved) { withheld += 1; } else { proved += 1; }
                match search::explore(&program, 4000, Passes::All) {
                    Ok(reports) => {
                        partly += usize::from(reports.iter().any(|r| r.status == Verdict::Unresolved));
                        for r in reports.iter().filter(|r| r.status == Verdict::Counterexample) {
                            println!("UNSOUND? {} {}\n{source}\n=====", r.function, r.detail);
                        }
                    }
                    Err(_) => partly += 1,
                }
            }
            println!("TOTAL proved {proved} open {open} refuted early {refuted_early} proof withheld by prove {withheld} not searched to the end {partly}");
        };
        std::thread::Builder::new().stack_size(STACK_BYTES).spawn(work).unwrap().join().unwrap();
    }
