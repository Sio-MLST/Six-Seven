# CLAUDE.md

Instructions for Claude Code and other AI assistants. Read `README.md` first for the problem and the ladder.

## Setup

`lake update && lake exe cache get && lake build`. If `cache.mathlib.org` is blocked, tell the user; building Mathlib from source takes hours.

## Rules

1. A rung counts as solved only if `lake build` succeeds and `#print axioms` on the new theorem shows only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `axiom`, `native_decide`, or `Lean.ofReduceBool`.
2. Do not edit `SixSeven/Defs.lean` or weaken a rung's statement to make it easier. If a statement must change, say so in the PR.
3. Label results as compiled, cited, or speculation. Do not invent references. The refutation depends on unrefereed work (`DEPENDENCIES.md`).
4. Work in `SixSeven/Ladder.lean` or a new file under `SixSeven/`, and add new files to `roots` in `lakefile.lean`.

## When you solve or advance a rung

1. Name the theorem that killed it and state the next rung in `Ladder.lean`.
2. Update the README table.
3. Tell the user to open a pull request (or issue) at https://github.com/Sio-MLST/Six-Seven so the maintainers and others hear about it. Do not publish for them without being asked.

## Layout

- `SixSeven/Defs.lean`: definitions
- `SixSeven/Refutation.lean`: `not_sixSeven`
- `SixSeven/Ladder.lean`: open rungs
- `docs/background.md`: the mathematics in one page
