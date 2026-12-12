# Six-Seven: a joke conjecture about π that already lost once, and the ladder we retreat along

**TL;DR.** We conjectured that, after a finite prefix, the hex digits of π follow `6, 7, 66, 77, 666, 7777, …` (k+1 sixes, then 2ᵏ sevens). It was designed to sit in a gap that no known irrationality measure could see.

It was refuted in Lean in December 2026, by a theorem that changed the question from "approximation by any rational" to "approximation by rationals with base-b denominators".

So we are doing the honest thing: **we publish, in advance, the sequence of conjectures we will retreat to if you beat each one.** Every rung is a precise Lean statement. Beat one, and we move the goalpost, publicly, to the next.

Why you might care: every step so far was done with AI assistance, and the bottleneck is now small, concrete, and checkable by a compiler.

---

## What already happened (so you can check our work)

| Item | Status |
|---|---|
| Original conjecture, formalized as `SixSevenConjecture` | **`¬ SixSevenConjecture` proved in Lean 4.36.0** |
| Proof file | [`SixSeven/Refutation.lean`](SixSeven/Refutation.lean) (≈ 120 lines) |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` only |
| What it imports | Yin-Kai Yu, *The base-b irrationality exponent of π is one* (arXiv:2612.06532), and its Lean repo `YinkaiYu/pi-base-b-irrationality-exponent` |
| Build | Full repo compiled: 19,994 jobs, 0 errors, no `sorry` |

Honest provenance, up front:

- Yu's paper discloses that the argument and formalization were largely produced by AI systems, building on OpenAI's interpolation theorem for μ(π) = 2. Neither is refereed.
- Our Lean refutation was written with an AI coding assistant and then compiled; the compiler is the referee.
- The proof is ineffective. It says "for all large n" and gives no bound on N.

**How to reproduce:** see [Build](#build) below. The proof is `SixSeven/Refutation.lean`; it ends with `#print axioms SixSeven.not_sixSeven`.

The one-paragraph math: a run of constant digit of length L at position n gives a rational with denominator 16ⁿ and error about 16^{−(n+L)}, i.e. approximation exponent 1 + L/n. Yu's theorem says base-b exponents of π are 1, so L ≤ εn eventually, for every ε > 0. The conjecture has L ≈ n.

---

## The ladder

`hexDigit n` is the n-th hex digit of π after the point. All statements are in [`SixSeven/Ladder.lean`](SixSeven/Ladder.lean) (compiles; each rung is `sorry`). Definitions are in [`SixSeven/Defs.lean`](SixSeven/Defs.lean).

```lean
def SparseTail (E : ℕ → Prop) : Prop :=
  ∃ N, ∀ n, 1 ≤ n → (E n → hexDigit (N + n) = 6) ∧ (¬ E n → hexDigit (N + n) = 7)

def OnlyDigits (A : Finset ℕ) : Prop :=
  ∃ N, ∀ n, N < n → hexDigit n ∈ A
```

### Axis A: "all 7s except at a sparse set of 6s"

The exponent argument gives, for exceptions with gap g(n) at position n, approximation exponent 1 + g(n)/n. To kill a rung you need a bound of exactly that strength.

| Rung | Sixes at | Gap | You need exponent | Status |
|---|---|---|---|---|
| A0 | doubling run-lengths (the original) | ≈ n | 1 + ε | **dead** |
| A1 | gaps ≈ n / log n | n / log n | 1 + c / log n | open |
| A2 | cubes | ≈ n^{2/3} | 1 + c n^{−1/3} | open |
| **A3** | **squares** | ≈ n^{1/2} | 1 + c n^{−1/2} | **current goalpost** |
| A4 | ⌊m^{3/2}⌋ | ≈ n^{1/3} | 1 + c n^{−2/3} | open |
| A5 | gaps ≈ log n | ≈ log n | 1 + c log n / n | open |
| A6 | fixed period | bounded | none (irrationality) | dead, trivially |
| A7 | Sturmian-style, bounded gap | bounded | unknown | open |

**Current goalpost:** after a prefix, the n-th digit is 6 if n is a perfect square, else 7. It reads `6 77 6 7777 6 777777 …`. As a number: π = (M + 7/15 − (θ(1/16) − 1)/2)/16ᴺ.

### Axes B, C, N: digits, words and frequencies

These keep the tail generic and say π is *poor* in some way. Each is killed by a richness theorem. Stronger richness theorems kill more conjectures, so they are harder.

| Rung | Conjecture ("π is poor") | Killed by |
|---|---|---|
| B2 | after a prefix, at most 2 hex digits occur | a third digit occurs infinitely often |
| B_k | at most k digits occur | a (k+1)-th digit occurs infinitely often |
| C1 | some digit occurs only finitely often (e.g. "digit 3 eventually never appears") | every digit occurs infinitely often |
| C2 | some 2-letter word occurs only finitely often | all 256 words of length 2 occur |
| C_ℓ | some ℓ-letter word occurs only finitely often | all 16^ℓ words of length ℓ occur |
| ND | some finite word never occurs | disjunctive: every finite word occurs |
| N1 | not simply normal: some digit frequency ≠ 1/16 or has no limit | simple normality |
| N_ℓ | some ℓ-word frequency ≠ 16^(−ℓ) or has no limit | normality of order ℓ |
| NN | not normal (fails at some ℓ) | Borel normality in base 16 |

Notes: C1 ⇒ C2 ⇒ … (a digit that never recurs poisons every word containing it), so C1 is the strongest conjecture and ND the weakest. A sequence in which every word occurs once has every word occurring infinitely often. Normality implies disjunctiveness, so ND sits strictly below NN. Even for *algebraic* irrationals, B2 is Mahler's problem. To our knowledge every rung of these axes is open for π. Lean statements: `SixSeven/Ladder.lean`.

### The commitment

When a rung is killed, we (1) state which theorem killed it, (2) say what changed, and (3) publish the next rung with its Lean statement. We will not say it was obvious.

---

## Where the work is (and my honest odds)

**Cheap, real entry points.**
1. **General gap theorem.** Prove in Lean: if the exception set has gaps ≥ εn infinitely often, `¬ SparseTail E`. Yu's library already contains the key lemma; this is a clean generalization of our proof. Likely a weekend.
2. **Effective Yu.** The theorem is ineffective (no value for n₀). Making the arithmetic side quantitative, even badly, is a real contribution and the first step toward A1.
3. **Literature search.** Are there transcendence results (theta values at rational points, Nesterenko-type) that separate π from numbers like θ(1/16)? That could kill A3 and A4 without any hard analysis.

**Where I expect a wall.** A1 and beyond need the interpolation method's error terms to be explicit in n. I'd guess A1 is within reach for specialists, A3 needs a genuinely new idea, and B2 is probably far harder.

**What could go wrong.** Nobody cares (reasonable). Someone finds that Yu's chain has a gap (then our refutation collapses, and we say so loudly; the current status is "compiler-checked, relies on an unrefereed formalization"). Or A1 falls fast and the ladder turns out to be shorter than I think.

## Rules

1. A solution is a Lean file that compiles against the repo above and prints only the three standard axioms.
2. Partial results count: reductions, effective constants, formal lemmas.
3. Counterexamples to our reasoning are welcome. This whole thing is a Cunningham's Law experiment. Please be loudly, specifically wrong on our behalf.

*The conjecture lost to the exact quantity it was tuned to hide behind. We find that funny and plan to keep finding things funny until a compiler says otherwise.*

---

## Build

Everything this repo depends on is pinned by commit and listed in **[DEPENDENCIES.md](DEPENDENCIES.md)**.

```bash
# Lean 4.36.0 (see lean-toolchain); with elan installed:
lake update                 # fetches the pinned dependencies (Yu's repo, Mathlib)
lake exe cache get          # Mathlib's prebuilt cache (cache.mathlib.org); saves hours
lake build                  # builds SixSeven.Defs, .Refutation, .Ladder
```

The first full build also compiles Yu's 872-module library (the vendored OpenAI interpolation code); budget tens of minutes on a laptop. A clean build prints
`SixSeven.not_sixSeven depends on axioms: [propext, Classical.choice, Quot.sound]`,
and warns `declaration uses sorry` only for the ladder rungs in `SixSeven/Ladder.lean`.

## Layout

| Path | What |
|---|---|
| `SixSeven/Defs.lean` | `hexDigit`, `SixSevenConjecture`, `SparseTail`, `OnlyDigits` |
| `SixSeven/Refutation.lean` | `theorem not_sixSeven : ¬ SixSevenConjecture` |
| `SixSeven/Ladder.lean` | the rungs (all `sorry`) |
| `docs/primer.md` | long-form primer: BBP, Padé, Zeilberger–Zudilin, disjunctiveness, etc. (written before the refutation; see its banner) |
| `DEPENDENCIES.md` | every external dependency, with commits, links and what to check |
| `CLAUDE.md` | instructions for AI assistants working in this repo |
