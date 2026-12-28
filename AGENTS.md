# Agents

When asked to 'Continue developing the language', open [STATUS.md](STATUS.md) first.

## Workflow

1. The orchestrator reads STATUS, takes the next task from the milestone plan and sets priorities.
2. The orchestrator delegates research, implementation, docs and testing to the owner's designated implementation agent, a separate local agent chosen under the personal instructions and run through its local command line. Independent review goes to a fresh reviewer session that did not write the change. Each delegation names the goal, the files that agent owns and the acceptance checks. If an agent stops with partial work, the orchestrator records what is done in STATUS, then resumes from that state or hands it to a new agent, and meanwhile continues every task the stop does not block.
3. The orchestrator integrates the results and validates them with the commands in [benchmarks/README.md](benchmarks/README.md).
4. The orchestrator updates STATUS and the milestone checkboxes.

## Owner decisions

The project owner decides consequential commitments. These include public contracts, syntax, output shapes, exit codes, stored formats and trust rules. Bring a concrete draft or diff, keep working on everything that does not depend on it, and log the outcome in [decisions/README.md](decisions/README.md).

## Ground rules

- To write or change a `.rule` file, read [GUIDE.md](GUIDE.md) first. `tests/docs.rs` runs what the guide and the README show.
- Follow the owner's personal instructions.
- Build with `cargo build --release` and run commands at the project root against `target/release/rulebound`. Each agent copy uses its own `target/` directory.
- Keep tests isolated per agent with temp paths and ephemeral ports.
- Commit and push only when the owner asks, never skip the commit gate, and release nothing without a yes from the owner.
