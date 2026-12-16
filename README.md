# Six-Seven

**Harnessing Cunningham's Law through Brandolini's Law: posting absurd conjectures about π in Lean, so the internet expends orders of magnitude more rigor refuting them than it took to invent them.**

## The point

The best way to get a right answer online is to post a wrong one (Cunningham's Law). Refuting nonsense takes far more effort than making it up (Brandolini's Law). So we post precise, absurd claims about the digits of π, each one a Lean statement, and let the compiler and whoever shows up do the refuting. The claims are jokes, but they are chosen to sit just past what is currently provable, and each refutation is a real theorem on the way to the open question of whether π is normal.

The first joke: after some finite prefix, the digits of π read

`6 7 66 77 666 7777 6666 77777777 …`

with one more six each time and twice as many sevens. It is [refuted in Lean](SixSeven/Refutation.lean), in decimal, in hex and in every other base. The [ladders](#the-ladders) below are the next jokes: weaker and weaker claims, each waiting to be beaten.

Layout: [`SixSeven/`](SixSeven) has the definitions, the refutation and the ladder statements; [`a7/`](a7) the Sturmian refutation; [`erh/`](erh/ERH) the BBP formula and the hex-digit reductions. This README is the only documentation.

## How the first joke fell

A long run of one digit makes π very close to a fraction. Precisely, in base b, if the digits at positions n+1 to n+L are all d, cut π off after position n and repeat d forever. The result is a fraction with denominator (b−1)·bⁿ, within b^(−(n+L)) of π, so a run of length L at position n is a rational approximation of exponent about 1 + L/n. Results that say π is never unusually close to fractions therefore limit how long runs can be.

What is known about approximating π:

| Result | Says |
|---|---|
| Dirichlet | any irrational has infinitely many approximations of exponent 2 |
| Zeilberger–Zudilin (2020) | π has only finitely many of any exponent above 7.1033 |
| OpenAI (2026) | π has only finitely many of any exponent above 2 |
| Yu (2026) | with denominators bⁿ, π has only finitely many of any exponent above 1 |
| Yu, *Ridout's theorem for π* (2026) | with prime parts of p and q weighted in, \|π − p/q\| > s_P(\|p\|)·s_D(q)/q^(2+ε); consequence: π has at least (2−δ)k distinct length-k factors for infinitely many k, in every base |

The 2026 results are unrefereed; their proofs are formalized in Lean, and the build checks those formalizations. Yu's result: for every ν > 1, |π − p/bⁿ| > b^(−nν) for all large n. So for every ε > 0, far enough out no run of one digit has length εn at position n. The first joke's runs of sevens are about n/2, so it fails. The result is ineffective: it gives no explicit "far enough".

## The ladders

Every statement is posed in decimal and in hex, in [`SixSeven/Ladder.lean`](SixSeven/Ladder.lean). The two bases are separate conjectures, and refuting either counts. Use whichever you like: hex has the BBP formula, decimal has nothing to translate.

**Ladder 1: all sevens, with a six at each position in a set.** Positions are counted from the end of the prefix.

| Sixes at | Run of sevens near position n | Lean | Status |
|---|---|---|---|
| the first joke | about n/2 | `not_sixSeven`, `not_sixSeven_decimal` | refuted |
| perfect cubes | about 3n^(2/3) | `cubes_dec`, `cubes_hex` | next frontier |
| perfect squares | about 2n^(1/2) | `squares_dec`, `squares_hex` | open |
| ⌊m^(3/2)⌋ | about n^(1/3) | `three_halves_dec`, `three_halves_hex` | open |
| about every log n positions | about log n | `log_gaps_dec`, `log_gaps_hex` | open |
| a fixed period | bounded | | refuted (π is irrational) |
| a Sturmian pattern (any rotation word) | bounded | `not_sturmianTail` in [`a7/A7.lean`](a7/A7.lean) | refuted, see below |

From the cubes down, the runs have length L(n) with L(n)/n → 0, so they give exponent 1 + o(1), which Yu's theorem does not exclude. Refuting a rung needs, roughly, that for all large n no fraction with denominator (b−1)·bⁿ lies within b^(−n−L(n)) of π, with L(n) about 3n^(2/3) for the cubes and 2n^(1/2) for the squares. Sparser exceptions need a weaker bound, so fourth powers and higher need less than the cubes.

**Sturmian tails (refuted, 12 Dec 2026).** [`a7/A7.lean`](a7/A7.lean) proves, in every base b ≥ 2, that no tail of π's digits is a letter-to-letter coding of a mechanical (rotation) word:

```lean
theorem A7.not_mechanical_tail (b : ℕ) (hb : 2 ≤ b) (α ρ : ℝ) (f : ℤ → ℕ) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, digit b (N + n + 1) = f (mech α ρ n)
theorem A7.not_sturmianTail (b : ℕ) (hb : 2 ≤ b) (α ρ : ℝ) : ¬ SturmianTail b α ρ
```

A mechanical word has at most k+1 factors of length k (proved here from Mathlib only), while Yu's *Ridout's theorem for π* (Theorem 1.3, imported as `PiBlocks.pi_complexity_two`) gives π more than (2−δ)k factors for infinitely many k. The result is ineffective. Axioms: the standard three, no `sorry`. To check, clone [`YinkaiYu/pi-ridout-theorem`](https://github.com/YinkaiYu/pi-ridout-theorem) at `cd15c3cb954bcfae74d765b29ef142d2dbb22352`, run `lake exe cache get && lake build BlocksPi DigitSemantics` (about 20,000 jobs), then `lake env lean /path/to/A7.lean`.

**Ladder 2: which digits and words occur.** A tail that mixes digits without long runs gives no good approximations, so Yu's theorem says nothing about it. The numbers whose digits eventually use only two values have Hausdorff dimension log 2 / log b, hence measure zero, but π could still be one of them as far as anyone has proved.

| Joke | Refuting it means proving | Lean |
|---|---|---|
| eventually only two digits occur | a third digit occurs infinitely often | `three_digits_dec`, `three_digits_hex` |
| some digit eventually stops | every digit occurs infinitely often | `every_digit_dec`, `every_digit_hex` |
| some finite word never occurs | π is disjunctive | `disjunctive_dec`, `disjunctive_hex` |
| some digit has the wrong frequency | π is simply normal | `simply_normal_dec`, `simply_normal_hex` |
| some word has the wrong frequency | π is normal | `normal_dec`, `normal_hex` |

The rows are in increasing strength. Normal implies disjunctive, not conversely: every word can occur while one digit takes half of all positions. Ladder 2 is open, even for algebraic irrationals such as √2, where the first row is a question of Mahler. Normality of π in base 2, and so in base 16, would follow from Bailey and Crandall's Hypothesis A on BBP-type constants, which is also open.

**Hex and BBP.** The BBP formula, π = Σₖ 16^(−k) (4/(8k+1) − 2/(8k+4) − 1/(8k+5) − 1/(8k+6)), computes the n-th hex digit of π without the earlier ones. It is formalized in [`erh/ERH/BBP.lean`](erh/ERH/BBP.lean). [`erh/ERH/Reduction.lean`](erh/ERH/Reduction.lean) proves that `three_digits_hex` and `every_digit_hex` follow from the hypotheses `HitsEveryBucket` and `HitsThirdBucket` about `fract (S n)`, where S n is the finite BBP part of 16ⁿπ (both unproved). It also proves `fract (S (n+1)) = fract (16·fract (S n) + c (n+1))`, so `fract (S n)` is just the orbit of x ↦ 16x + (small rational) mod 1 and the reduction adds no information beyond the shift orbit. [`erh/ERH/Statement.lean`](erh/ERH/Statement.lean) states the Extended Riemann Hypothesis (unproved). With Hooley's theorem it gives Artin-type facts about the order of 16 mod primes, but we know no derivation of either target from them: those facts control one prime at a time, while `fract (S n)` is a sum of about n terms. No BBP-type formula is known in base 10.

The ladders are our guess at the way up, not a map. If you see a better stepping stone, propose it.

## Noted: related results that don't (yet) bear on a rung

- **Subspace theorem allowing π.** OpenAI's release of 12 Dec 2026 includes a subspace theorem, proved in Lean, whose coefficients at infinity may lie in a field containing π (`OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`). We don't yet see what it would help us refute.
- **Claimed proof of Schanuel's conjecture.** OpenAI, *Schanuel's conjecture*, 9 Dec 2026 (`openai/math`, `preprints/Schanuels-conjecture-December-11-2026/paper.pdf`); we have not checked it. Even if true it gives transcendence degrees of values of exp and log, so no approximation exponents (Ladder 1) and nothing on which digits occur (Ladder 2). It does not treat theta values, so it does not settle the transcendence question in item 3 below.

## Where to start

1. **Lean, easy:** generalize the refutation. If the gaps between sixes are at least εn infinitely often, the tail is impossible. The key lemma is in Yu's library.
2. **Effective version:** an explicit rate in Yu's theorem, even a weak one, attacks Ladder 1.
3. **Literature:** the squares joke makes π a rational combination of 1 and Σ b^(−m²), a theta value at a rational point, so refuting it needs π, that theta value and 1 to be ℚ-linearly independent. Does any known transcendence result give that?

## Build

```bash
lake update && lake exe cache get && lake build   # SixSeven
lake build ERH                                    # the BBP and ERH files
```

The first build compiles Yu's library and takes a while. A clean build prints the axioms of `not_sixSeven` and `not_sixSeven_decimal` as `[propext, Classical.choice, Quot.sound]`, and warns `sorry` only on the ladder statements (and, for `lake build ERH`, on `ERH.Statement`). `a7/` is built separately, as described above. Add new Lean files to `roots` in `lakefile.lean`.

The proofs use Yu's Lean formalization, pinned in `lakefile.lean`: [`YinkaiYu/pi-base-b-irrationality-exponent`](https://github.com/YinkaiYu/pi-base-b-irrationality-exponent), which includes OpenAI's theorem and Mathlib.

## Contribute

Refuted a rung, made partial progress, or have a better joke? [Open an issue](https://github.com/Sio-MLST/Six-Seven/issues) or a pull request. We'll look at it and update the ladders.

## References

- Yin-Kai Yu, *The base-b irrationality exponent of π is one*, arXiv:2612.06532.
- Yin-Kai Yu, *Ridout's theorem for π*, arXiv:2612.11441.
- OpenAI, `openai/math`, release of 12 Dec 2026.
- OpenAI, *Schanuel's conjecture*, preprint, 9 Dec 2026, `openai/math`.
- OpenAI, *The irrationality exponent of π is 2*, preprint, 24 Sep 2026 (Yu cites `openai/math` revision `3344da59991ed94f9ba711217b29c1d760badfa6`).
- D. Zeilberger and W. Zudilin, *The irrationality measure of π is at most 7.103205334137…*, arXiv:1912.06345.
- D. H. Bailey and R. E. Crandall, *On the random character of fundamental constant expansions*, Experiment. Math. 10 (2001).
- J. C. Lagarias, *On the normality of arithmetical constants*, arXiv:math/0101055.
- B. Adamczewski and Y. Bugeaud, *On the complexity of algebraic numbers I*, Ann. of Math. 165 (2007).
