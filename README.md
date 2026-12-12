# Six-Seven

**An open problem about the digits of π, set up so you can attack it in Lean.**

We conjectured that, after a finite prefix, the hex digits of π read `6, 7, 66, 77, 666, 7777, …`. It was a joke, and it is now [disproved in Lean](SixSeven/Refutation.lean), in hex and in decimal. So we moved the goalpost. The current one:

> After some finite prefix, the n-th hex digit of π is **6 if n is a perfect square, and 7 otherwise.**
>
> `6 77 6 7777 6 777777 6 …`

That is the problem: [`rungA_squares`](SixSeven/Ladder.lean).

Latest news: [UPDATES.md](UPDATES.md).

## Why it is hard, but not hopeless

A proven theorem (Yu, 2026) says |π − p/bⁿ| > b^{−nν} for every ν > 1 and all large n. That forbids a run of one digit of length εn at position n, which is what killed the original. The squares conjecture has runs of length about 2√n, which is far below εn, so the theorem says nothing.

Roughly, you would need a quantitative version: |π − p/16ⁿ| > 16^{−n−c√n} for all large n and some c < 2. That strengthens one known theorem. It does not need normality of π.

## Where to start

1. **Easy, in Lean:** show that if the exception set has gaps ≥ εn infinitely often, then `¬ SparseTail E`. This generalizes our proof, and the key lemma is already in Yu's library.
2. **Medium:** make Yu's theorem effective, with explicit n₀ or an explicit rate ε(n). Even a weak rate gives a new rung.
3. **Literature:** is π separated from numbers like Σ16^{−m²} (a theta value at a rational point) by any known transcendence result?
4. **Anything else on the ladder below.**

## The ladder

When a rung is killed, we say which theorem killed it and move to the next. Statements: [`SixSeven/Ladder.lean`](SixSeven/Ladder.lean).

**Sparse exceptions** ("all 7s, except 6s at positions E"). Denser exceptions are harder to kill.

| Sixes at | Gap near n | Status |
|---|---|---|
| doubling run lengths (the original) | ~ n | **dead** |
| gaps ~ n / log n | n / log n | open |
| cubes | n^{2/3} | open |
| **squares** | n^{1/2} | **current goalpost** |
| ⌊m^{3/2}⌋ | n^{1/3} | open |
| gaps ~ log n | log n | open |
| fixed period | bounded | dead (π is irrational) |

**Poor digit statistics.** Each conjecture is killed by the theorem on its right.

| Conjecture | Killed by |
|---|---|
| only 2 hex digits occur infinitely often | a third digit occurs infinitely often |
| some digit occurs only finitely often | every digit occurs infinitely often |
| some word of length ℓ occurs only finitely often | every word of length ℓ occurs |
| some finite word never occurs | π is disjunctive |
| a digit or word has the wrong frequency | normality (order ℓ, or all ℓ) |

All of these are open for π. Even for algebraic irrationals, "only two digits" is Mahler's open problem.

## Build

```bash
lake update && lake exe cache get && lake build
```

The first build compiles Yu's library and takes a while. A clean build prints `SixSeven.not_sixSeven depends on axioms: [propext, Classical.choice, Quot.sound]` and warns `sorry` only on the ladder rungs.

The refutation uses Yu's Lean formalization, pinned in `lakefile.lean`: [`YinkaiYu/pi-base-b-irrationality-exponent`](https://github.com/YinkaiYu/pi-base-b-irrationality-exponent), which includes OpenAI's interpolation theorem and pulls in Mathlib. Neither paper is refereed yet; the Lean build, which checks their proofs too, is the check. The proof is ineffective: no explicit bound on where the contradiction happens.

## Background

[BACKGROUND.md](BACKGROUND.md) explains the mathematics on one page: why digit runs are rational approximations, what is known about π, the digit-statistics ladder, and references.

## Contribute

The ladder is a guess, not a map. The real goal is a path toward normality of π, and the best stepping stones may be ones we haven't thought of. If you have a conjecture that is absurd-looking, plausibly refutable, and whose refutation would still move the needle, propose it, as an issue or pull request. We would rather hear a wrong conjecture than not hear anything.

Made progress on any rung, or solved one? [Open an issue](https://github.com/Sio-MLST/Six-Seven/issues) or a pull request and tell us. We'll look at it and update the ladder.

Using Claude Code? [`CLAUDE.md`](CLAUDE.md) has the setup.
