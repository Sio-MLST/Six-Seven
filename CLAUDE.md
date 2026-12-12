# CLAUDE.md

Guidance for AI assistants (and humans) working in this repository.

## What this repo is

A running joke with real mathematics: the **Six-Seven conjecture** (after a finite prefix, the hex digits of π read 6, 7, 66, 77, 666, 7777, …) was refuted in Lean. This repo holds the refutation and a **ladder of successor conjectures** that we publicly commit to retreating to when a rung is killed. See `README.md`.

## Ground rules

1. **Work directly on `main`. Do not create branches.** (Owner's instruction.) Commit small, push to `main`.
2. **Never mark a rung solved unless** the Lean file compiles with `lake build` **and** `#print axioms` of the new theorem shows only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no new `axiom`, no `native_decide`, no `Lean.ofReduceBool`.
3. **Do not edit the definitions in `SixSeven/Defs.lean`** to make a statement easier. If a definition looks wrong, say so in an issue and explain why; do not silently change it. Changing a rung's statement changes the conjecture and must be called out in the commit message.
4. **When a rung falls,** follow the commitment in `README.md`: say which theorem killed it, move the goalpost to the next rung, state the new rung in Lean, and update the table. Do not describe the dead rung as obviously false.
5. **Report honestly.** Mark claims as proved (compiled), cited (with a reference), or speculation. Never present an unrefereed paper as established. The refutation of the original conjecture depends on unrefereed AI-assisted work; keep saying so.
6. Do not fabricate citations or arXiv identifiers. If you are not sure a reference exists, say so. Existing identifiers in the docs were supplied by contributors and not all independently verified.

## Build

```bash
lake update && lake exe cache get && lake build
```

Lean toolchain is pinned in `lean-toolchain`. Dependencies are pinned in `lakefile.lean` / `lake-manifest.json` and documented in `DEPENDENCIES.md`. If the sandbox blocks `cache.mathlib.org`, Mathlib will build from source (hours); ask for the host to be allowed.

## Layout

- `SixSeven/Defs.lean`: definitions (`hexDigit`, `SixSevenConjecture`, `SparseTail`, `OnlyDigits`).
- `SixSeven/Refutation.lean`: `not_sixSeven`, built on `PiPower.pi_no_constant_digit_block` from Yu's library.
- `SixSeven/Ladder.lean`: the open rungs (`sorry`).
- `docs/primer.md`: long-form primer; written before the refutation and carries a banner saying so.

## Where progress is most likely

1. Generalize `not_sixSeven` to: if the exception set has gaps ≥ εn infinitely often, then `¬ SparseTail E`.
2. Make Yu's theorem effective or quantitative with an explicit ε(n); this is the road to the first rungs.
3. Literature check: do transcendence results for theta values at rational points separate π from the squares number?

## Style

Lean: keep proofs short and readable, use the `SixSeven` namespace, avoid heavy automation where a plain argument works. Docs: plain, specific, no hype.
