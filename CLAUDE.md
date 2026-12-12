# CLAUDE.md

Instructions for AI assistants (and humans) working here. Read `README.md` first.

## Rules

1. Work on `main`. Do not create branches. Commit small and push.
2. A rung is solved only when the Lean file builds with `lake build` and `#print axioms` of the new theorem shows only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `axiom`, `native_decide`, or `Lean.ofReduceBool`.
3. Do not change definitions in `SixSeven/Defs.lean` to make a statement easier. Changing a rung's statement changes the conjecture; if you do it, say so in the commit message.
4. When a rung falls: name the theorem that killed it, state the next rung in `Ladder.lean`, and update the README table.
5. Be accurate about status. Label results as compiled, cited, or speculation. Do not invent references; if unsure a source exists, say so. The refutation depends on unrefereed work (`DEPENDENCIES.md`).

## Build

`lake update && lake exe cache get && lake build`

## Layout

- `SixSeven/Defs.lean`: definitions
- `SixSeven/Refutation.lean`: `not_sixSeven`
- `SixSeven/Ladder.lean`: open rungs
- `docs/background.md`: the mathematics in one page

## Style

Short readable Lean proofs in the `SixSeven` namespace. Plain prose in docs.
