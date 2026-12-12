# The Six–Seven Conjecture: A Deliberately Absurd Claim About π, and Why It Is Hard to Kill

*A primer on Diophantine approximation, BBP digit extraction, Padé machinery, and the strange fact that you can't currently prove π isn't a two-letter language.*

> **STATUS UPDATE (Dec 2026): the conjecture is dead.** A machine-checked Lean 4 proof of `¬ SixSevenConjecture` now exists. The body of this essay was written before that and describes the conjecture as open. Sections 6.1–6.3 and 9 in particular are now historical. Jump to the **Postscript** at the end for what happened, what it relies on, and the new goalpost.

**Legend.** Claims are tagged:
**[T]** = published theorem, cited from memory (verify before relying);
**[D]** = derived during the investigation behind this note, not peer-reviewed, not Lean-checked;
**[S]** = speculation or heuristic, which I'd bet on but cannot prove.
Corrections welcome. In fact, that's the point; see the last section.

---

## 1. The conjecture

Write π in hexadecimal: 3.243F6A8885A308D3…₁₆. Number the digits after the point 1, 2, 3, …

**Conjecture.** There is a finite prefix length N after which the hex digits of π read

```
6, 7, 66, 77, 666, 7777, 6666, 77777777, 66666, 7777777777777777, …
```

That is: for each k ≥ 0, a block of k+1 sixes followed by a block of 2ᵏ sevens.

There is no base conversion. 6 and 7 are hex digits (0110 and 0111 in binary). Hex is chosen because of BBP (§5); the digits are chosen because of the 67 meme. This is the entire scientific justification.

**Consequences, stated plainly.**

- 100% of hex digits are 7 (density 1).
- 0% are 6, but infinitely many are (the count of 6s in the first X digits is ~ (log₂X)²/2).
- Only finitely many digits are anything else.
- π stays irrational and transcendental. Nothing here makes π rational.

**Formal statement (Lean).** `hexDigit n = ⌊16ⁿπ⌋ mod 16`, `sixStart k = Σ_{i<k}(i+1+2ⁱ)`, `sevenStart k = sixStart k + k + 1`, and `SixSevenTail` asserts the existence of N such that `hexDigit (N + sixStart k + j + 1) = 6` for `j < k+1` and `hexDigit (N + sevenStart k + j + 1) = 7` for `j < 2ᵏ`. The goal `¬ SixSevenConjecture` is, as far as I can tell, open.

With m_k = 2ᵏ + k(k+3)/2 (start of the k-th seven-block, counted after the prefix) we have m_k + 2ᵏ = s_{k+1}, so the blocks tile the positive integers with no gaps.

---

## 2. Reformulation: a single equation

Let d_n ∈ {6,7} be the prescribed digit sequence and

> C = Σ_{n≥1} d_n 16^{−n} ≈ 0.6766776667777…₁₆.

**[D] Proposition.** The conjecture holds iff there exist integers M, N ≥ 0 with

> **π = (M + C) / 16ᴺ.**

*Why.* Every tail of d_n lies in (2/5, 7/15) ⊂ (0,1), so no carry can propagate, and ⌊16^{N+m}π⌋ mod 16 reads off d_m. (Both directions are a short induction.)

So the question is whether π lies in a specific countable set of reals: affine images of one explicit constant C. Note what's *not* going on: C is irrational (its expansion isn't periodic) and, **[D]** via Ridout's theorem with S = {2,3,5}, transcendental. So the usual first-aid kit (irrational, transcendental) doesn't distinguish C from π. They are both transcendental. Welcome to the problem.

Some other facts about C, derived along the way **[D]**: it has subword complexity ≈ L²/2, it is morphic but not automatic, its generating function Σ d_n zⁿ has the unit circle as a natural boundary (Pólya–Carlson), and 2 ≤ μ(C) ≤ 3. None of these is an obstruction to π = (M+C)/16ᴺ. They're the shape of the target, not a proof it's missed.

---

## 3. Why it feels trivially false, and why that feeling proves nothing

**The measure heuristic [S].** Reals whose hex digits all lie in {6,7} form a Cantor set of Hausdorff dimension log 2 / log 16 = 1/4. A fixed window of L digits of a random real is in {6,7}ᴸ with probability (1/8)ᴸ. By Borel–Cantelli, a random real has such tails with probability 0. The conjecture asks that π be one specific point of this measure-zero set.

**But π isn't random.** It is computable, with tiny Kolmogorov complexity; so is the pattern. Complexity cannot separate them. The "world would have to conspire" intuition is exactly right as a heuristic and exactly useless as a proof.

**Finite evidence.** π's hex digits are known to enormous depth, and BBP-style extraction has been run at isolated positions in the 10¹⁴–10¹⁵ range (as I recall; Percival's PiHex). They look like noise. That only forces N to be larger than whatever you've checked. The existential quantifier on N defeats all finite computation.

---

## 4. The ladder of absurdity: what *can* be refuted

Let's compare nearby claims. "Refuted" means: there's a known argument.

| Claim about the tail of π (hex) | Status |
|---|---|
| Eventually all 7s (or any periodic tail) | **Refuted**: π would be rational. |
| Eventually a runs-of-7s pattern whose run lengths are ≥ c × (current position), c > 6.1033 | **Refuted [T/D]** by the irrationality measure bound, §6. |
| Same, with any digit, any period (see §6 lemma) | **Refuted** in the same regime. |
| Same with c ≤ 6.1 | **Open.** |
| Original conjecture (run length ≈ position, c → 1⁻) | **Refuted (Dec 2026)**, see Postscript. |
| Any tail using only two digits | **Open** (I believe; see §7) |
| Eventually automatic tail | Open for π; such numbers are transcendental when irrational (Adamczewski–Bugeaud, via the Subspace Theorem), so no contradiction. |

Notice that refuting pattern X says nothing about pattern Y. There are uncountably many 6/7 tails; knocking down the loud ones leaves the quiet ones standing. The original sits in the quiet regime.

---

## 5. BBP: why hex, and what digit extraction really gives

The Bailey–Borwein–Plouffe formula (1995/1997) **[T]**:

> π = Σ_{k≥0} 16^{−k} ( 4/(8k+1) − 2/(8k+4) − 1/(8k+5) − 1/(8k+6) ).

Because the base is 16 and the denominators are linear in k, you can compute the n-th hex digit without the preceding ones: multiply by 16ⁿ, reduce the first n terms mod 1 with modular exponentiation, and the tail contributes a small correction. This is why hexadecimal is the natural arena.

**The BBP orbit [D].** Let r_j be the bracketed term; then

> r_j = (120j² + 151j + 47) / ((8j+1)(2j+1)(8j+5)(4j+3)) ≈ 15/(64 j²).

Define y_n = { Σ_{j≤n} 16^{n−j} r_j }, a rational number, and E_n = Σ_{t≥1} 16^{−t} r_{n+t} ≈ 1/(64 n²). Then {16ⁿπ} = {y_n + E_n}. In words: the digit stream of π is the orbit of the expanding map x ↦ {16x + r(n)} with kicks r(n) → 0 like n⁻². So the conjecture says this expanding orbit is trapped in [2/5, 7/15] forever, shadowing the repelling fixed point 7/15 for 2ᵏ steps at a time.

**Arithmetic of the orbit [D, unrefereed].** The common denominator D_n of the y_n satisfies log D_n ~ 6n. The reduced denominator of y_n is at least e^{(11/3 − o(1))n}, by finding primes (p ≡ 1 mod 8 in (2n+1, 8n+1], p ≡ 5 mod 8 in (2n+1, 8n+5], and p ≡ 3 mod 4 in ((8n+5)/3, 4n+3], for n ≥ 2) that divide exactly one summand and cannot cancel. Since 11/3 > 4 ln 2 ≈ 2.77, the rational grid containing y_n is *finer* than the target intervals of width 16^{−2ᵏ}. Writing the reduced denominator as R_n·M_n (R_n the product of those primes), the upper bound q_n | D_n gives log M_n ≤ (7/3 + o(1))n < 4 ln 2·n. The CRT step size 1/M_n therefore exceeds the target width, so at most one numerator lift can lie in the target. (The lower bound alone would not give uniqueness; the upper bound is essential.)

**What this buys: nothing decisive.** The reduction pins the conjecture to an explicit shrinking-target statement about a specific real number {15U_n/R_n + 15M_nE_n}, and says it's hit at every sparse n = N + m_k. That is a clean reformulation. It is not a contradiction; shrinking targets *can* be hit, and nothing here controls the fractional part. This is the same wall that Bailey and Crandall hit (2001): they showed base-2 normality of π would follow from a "Hypothesis A" about equidistribution of BBP-type orbits **[T, from memory]**, and Hypothesis A is open.

---

## 6. Diophantine approximation: where the conjecture hides

### 6.1 The exponent calculation

A run of L sevens starting at position m means the tail is ≈ 7/15, so

> π ≈ P / (15·16^m) with error ≈ 16^{−(m+L)}.

The denominator is Q ≈ 16^m·15, so the approximation exponent is about (m+L)/m = **1 + L/m**.

For the conjecture, L = 2ᵏ and m = N + m_k = N + 2ᵏ + O(k²), so **1 + L/m → 2 from below**. Not 2.0001. Two, minus dust. The pattern is calibrated (accidentally or by a malicious genius) to sit exactly on the generic threshold:

- **Dirichlet [T]:** every irrational has infinitely many approximations of exponent 2.
- **Roth [T]:** algebraic irrationals have none above 2+ε.
- **Ridout [T]:** if denominators are restricted to powers of finitely many primes (like 2, 3, 5 here), algebraic irrationals have none above 1+ε. This gives: in the expansion of an algebraic irrational, a run of length L at position m has L/m → 0. So the original conjecture could not hold for any algebraic number, since its runs have L/m → 1.

π is not algebraic, so Ridout is no help. We're stuck with measure bounds on π itself.

### 6.2 What is known about π: Zeilberger–Zudilin

The irrationality measure μ(π) is the infimum of μ such that |π − p/q| < q^{−μ} has finitely many solutions.

- Dirichlet: μ(π) ≥ 2. Conjecture: μ(π) = 2.
- Historical bounds **[T, approximate, from memory]**: Mahler 1953 (≈30); Mignotte 1974 (≈20); Chudnovsky (≈19.9 in 1982, ≈14.65 announced 1984; citation details uncertain); Hata 1993 (≈8.02); Salikhov 2008 (≈7.61).
- **Zeilberger–Zudilin 2020 [T]:** *"The irrationality measure of π is at most 7.103205334137…"*, by reworking a Salikhov-type construction through hypergeometric / Wilf–Zeilberger-style identities to sharpen the arithmetic estimate.

**2026 caveat [unverified].** A web search surfaces claimed 2026 preprints: a small improvement to about 7.1019 (Bai), a claimed μ(π) ≤ 6.0446, and a claim, attributed in Wikipedia to OpenAI and unverified, that μ(π) = 2. I have not read or checked any of these. Treat them as rumors until refereed. Even μ(π) = 2 would only give |π − p/q| ≥ q^{−2−ε}, which is strictly weaker than the q^{−(2−δ)} on 2-smooth-type denominators that refuting this conjecture would need. The run-length constant 6.1033 below would drop accordingly, but the conjecture (constant → 1⁻) would stay untouched.

> **If-verified box (Dec 2026).** I read Yu's paper (arXiv:2612.06532, PDF supplied) and fetched its Lean `Main.lean`; the final theorems there state exactly the claimed bounds. The paper's one imported input is the OpenAI interpolation theorem (its Theorem 2.1), and I have not checked that upstream library. The second preprint (arXiv:2612.11441) I have not seen.
>
> Even if the OpenAI claim μ(π) = 2 holds, it alone does not touch the conjecture: the Kempner–Shallit-type constant Σ 2^{−2^k} is badly approximable (μ = 2) yet has quadratic subword complexity and O(log N) digit changes (as noted by Bugeaud–Kim, arXiv:2510.02059, per the report).
>
> Two reported, unrefereed, largely AI-derived preprints by Yin-Kai Yu (arXiv:2612.06532, arXiv:2612.11441) claim a base-b irrationality exponent μ_b(π) = 1 and a Ridout-type bound for π. **If that chain is verified**, the conjecture dies in three ways:
> 1. *Fixed-base reduction [D].* With B = 15·16^M, q = 15·16^m divides B^{n+1} whenever m ≤ M(n+1). The conjecture then forces μ_B(π) ≥ 2/(1 + log₁₆15/M) → 2, contradicting μ_B(π) = 1 for large M (e.g. M = 100 gives about 1.98).
> 2. *S-smooth bound.* |π − p/q| > q^{−1−ε} for q with prime factors in {2,3,5} contradicts the approximants q = 15·16^{N+m_k} with error ≈ q^{−2+o(1)}.
> 3. *Digit changes.* A claimed C_b(N)/log N → ∞ contradicts the conjecture's O(log N) hex digit changes.
>
> Everything here rests on unverified interpolation/determinant estimates with, reportedly, only partial human review. A full Ridout theorem for π would still not show that three digits occur infinitely often; it kills this sparse-run schedule, not two-digit expansions in general.

So any tail of π gives infinitely many rationals with exponent ≈ 1 + L/m; the theorem forbids that exponent exceeding ≈ 7.1033. Hence:

> **[D] Repetition lemma (conditional on the cited bound).** Suppose the hex expansion of π contains, infinitely often, a word of period p starting at position m and repeating for total length L. Then eventually
> **L ≤ 6.1033·m + 7.1033·p**.

*Proof.* The periodic completion gives a rational with denominator 16^m(16^p − 1) ≲ 16^{m+p} and error ≲ 16^{−(m+L)}, nonzero since π is irrational; exponent ≈ (m+L)/(m+p). Compare with 7.1033. ∎

With p = 1: runs of a single digit (any digit 0..F, any base, with (base−1)·base^m as denominator). This kills "every run of sevens is 8× the digits so far" (exponent → 9), and everything with c > 6.1.

This is the closest thing to a genuine disproof I can state. It reaches runs c ≈ 6 times the position. The conjecture lives at c → 1, so it is **five units of exponent** away (7.1 vs. 2).

### 6.3 How the machinery works: Padé in one screen

Where do bounds like 7.1033 come from? **Padé approximation.** Construct integers p_n, q_n (via explicit integrals, usually Beukers-type, involving Legendre-like polynomials) so that

> |q_n π − p_n| ≈ A^{−n}, |q_n| ≤ Bⁿ.

Then **μ(π) ≤ 1 + log B / log A**. Two ingredients fight:

1. **Analytic:** the integral's size gives A.
2. **Arithmetic:** the coefficients are rational with denominators dividing lcm(1,…,n) ≈ eⁿ (prime number theorem). One must clear them. Cleverly, one can *divide out* common factors (the "d_n" and arithmetic-group tricks of Rhin–Viola, Hata, Salikhov, and Zeilberger–Zudilin), shrinking B.

The record 7.1033 is the best-known tradeoff. The original conjecture needs, in effect, a bound **below 2** on the sparse family of denominators 15·2^{4(N+m_k)}. The final reduction **[D]**:

> If for each N there's δ_N > 0 with |π − P/(15·2^{4(N+m_k)})| ≥ 2^{−(2−δ_N)·4(N+m_k)} for all large k and all P, then the conjecture is false.

**[S] A wild guess.** The denominators are *smooth* (only primes 2, 3, 5). A Padé construction whose q_n is divisible by a high power of 2 could, after cancelling against such a Q, give an S-unit-restricted exponent better than the general one. Primes ≥ 7 in lcm(1..n) likely dominate and ruin this, but I haven't checked, and I don't know if anyone has. If it worked, it would lower the constant 6.1; to touch the actual conjecture the constant would need to go below 1 (equivalently, the S-unit exponent below 2).

---

## 7. Digit-distribution hierarchy: the other attack, and a much weaker target

Here is the cleanest observation, and it's why I'd bet on the conjecture's falsity even more:

> The conjecture says only **two** hex digits occur infinitely often in π. To refute it, it suffices to prove that **any one more digit** occurs infinitely often.

The hierarchy of properties for a real number's expansion in base b:

```
normal
  ⇒ disjunctive (every finite word occurs; often "every word occurs infinitely often")
    ⇒ every digit occurs infinitely often
      ⇒ at least 3 digits occur infinitely often
        ⇒ at least 2 digits occur infinitely often   ⇐ irrationality, trivially
```

- **Normal:** every word w of length ℓ occurs with asymptotic frequency b^{−ℓ}. Open for π in every base; widely believed.
- **Disjunctive** ("rich"): every finite word occurs at least once (equivalently infinitely often). Strictly weaker than normality. Champernowne's constant is both. For π it is, to my knowledge, open in every base.
- Going down the chain, each step is weaker, and the conjecture lives at the very bottom: it says π is not even in the third level.

**[S/T]** To my knowledge it is not known that more than two digits occur infinitely often in the hex (or decimal) expansion of π. The conjecture exploits exactly that gap. If you can prove *any* step up from "≥ 2 digits infinitely often," the conjecture dies. Note how much weaker this is than normality: you don't need frequencies, you don't need all words, you need **one more letter**.

Yet nobody knows how. The reason is structural: our only handles on π's digits are (a) Diophantine, and weak (exponent 7.1 vs 2), and (b) the BBP orbit, which is a rational dynamical system whose long-term behavior is exactly what's unknown. The same barrier that stops us from proving normality stops us from proving "three digits," because we lack a way to say anything about π's digits at *all* positions beyond Diophantine thresholds.

---

## 8. Kolmogorov, complexity, and other roads that don't work

- **Subword complexity.** The pattern has complexity ≈ L²/2 **[D]**. Results of Adamczewski–Bugeaud and Ferenczi–Mauduit (via the Subspace Theorem, as I recall) forbid very low complexity for algebraic irrationals, but π is not algebraic, so they don't apply.
- **Transcendence criteria.** Mahler's method, Ridout, Subspace: all certify transcendence of C. π is also transcendental. A criterion that distinguishes them would need to be "C-specific," something like a functional equation linking F(1/16) to π. There is no known one.
- **Natural boundary of F(z).** Interesting, a property of the *function*, not of the *value* at 1/16.
- **Kolmogorov complexity.** π and the pattern both have short descriptions. No separation.

---

## 9. What a proof of falsity would look like

1. **Digits route.** Prove π's hex expansion has a third digit infinitely often. Probably requires BBP-orbit equidistribution (Hypothesis A flavor), or a new idea. *Hard.*
2. **Diophantine route.** An S-unit-flavored irrationality measure for π below 2 on denominators 15·2^r. *Very hard*: general μ(π) = 2 is itself a big open conjecture and wouldn't suffice.
3. **Hybrid [S].** Use BBP structure to show the CRT/shrinking-target conditions of §5 fail somewhere infinitely often. *Open and I don't see how.*

And a proof of *truth*? There's no mechanism. No structural bridge between C (a lacunary, morphic constant) and π (hypergeometric, period-like). I expect it to be false and not to be provable true.

---

## 10. Cunningham's Law, and honest provenance

> *The best way to get the right answer on the internet is not to ask a question; it's to post the wrong answer.*

This note came out of an adversarial exchange in which claims were stated confidently and then audited. Errors caught along the way include: a reversed inequality in the first irrationality-exponent proof; a false "this prime divides only one denominator" claim in the BBP analysis; a misuse of Dirichlet's theorem for a prescribed denominator; a mislabelled use of Fabry's theorem; and a floating-point slip in continued-fraction partial quotients. Each was fixed. Others remain possible.

**Please break something.** In particular:

1. Is it really open that π has ≥ 3 distinct hex digits infinitely often? (If there's a theorem, the conjecture is dead and I'd like the citation.)
2. Is my recollection of the Bailey–Crandall Hypothesis A correct?
3. Does a Padé/S-unit argument improve the constant 6.1033 on 2-smooth denominators?
4. Are the BBP reduced-denominator bounds in §5 right?

If you can answer #1, you've disproved the conjecture without ever touching the pattern. Sorry, and you're welcome.

---

### Appendix: quick reference

- m_k = 2ᵏ + k(k+3)/2, s_k = k(k+1)/2 + 2ᵏ − 1, m_k + 2ᵏ = s_{k+1}.
- Θ := 15C − 6 = Σ_k (16^{−m_k} − 16^{−s_{k+1}}); Θ = [0; 17, 16, 15, 272, 119, 1, 67, …] **[D]**.
- For π: 16ᴺπ − M = C ⟺ the conjecture.
- Approximation exponent from the k-th seven-block: 1 + 2ᵏ/(N + m_k) → 2.
- Known: μ(π) ≤ 7.1032… (Zeilberger–Zudilin 2020). Conjectured: μ(π) = 2.

---

## References (as supplied; identifiers not all independently checked)

**Base-b exponent, S-smooth bounds, digit changes**
- Yin-Kai Yu, *The base-b irrationality exponent of π is one*, arXiv:2612.06532 (Dec 2026). Lean repo: github.com/YinkaiYu/pi-base-b-irrationality-exponent. Zenodo 10.5281/zenodo.24798489.
- Yin-Kai Yu, *Ridout's theorem for π*, arXiv:2612.11441 (Dec 2026). Repo: github.com/YinkaiYu/pi-ridout-theorem.

**Upstream μ(π) = 2**
- OpenAI, *The irrationality exponent of π is 2* (Family 017, 24 Sep 2026), github.com/openai/math, with Lean under `lean/OAI/NumberTheory/PiExponent`.

**Classical record**
- Zeilberger–Zudilin, *The irrationality measure of π is at most 7.103205334137…*, Mosc. J. Comb. Number Theory 9 (2020); arXiv:1912.06345.
- Y. Bai, *The irrationality measure of π is at most 7.101862832357*, arXiv:2609.11276v2.

**Complexity and restricted denominators**
- Bugeaud–Kim, *On the b-ary expansion of a real number whose irrationality exponent is close to 2*, Math. Scand. 132 (2026); arXiv:2510.02059.
- Bugeaud–Kaneko–Kim, *On the irrationality exponent of real numbers with low complexity expansion*, arXiv:2510.17177.
- Rivoal, *Convergents and irrationality measures of logarithms*, Rev. Mat. Iberoam. 23 (2007).
- Amou–Bugeaud, *Exponents of Diophantine approximation and expansions in integer bases*, J. London Math. Soc. 81 (2010).
- Barsky–Muñoz–Pérez-Marco, *On the genesis of BBP formulas*, Acta Arith. 198 (2021); arXiv:1906.09629.
- Bailey–Crandall, *On the random character of fundamental constant expansions*, Experiment. Math. 10 (2001); Lagarias, *On the normality of arithmetical constants*, arXiv:math/0101055.

---

## Postscript: the conjecture lost, to a theorem it was designed to dodge

**The joke.** The whole conjecture was tuned so that every approximation exponent landed at 2 − o(1). That is just under the ceiling that every known irrationality-measure argument could see (μ(π) ≤ 7.1), and exactly at the wall that Roth and Ridout enforce for algebraic numbers. It was a conjecture built to stand in the one gap that no theorem covered.

Then someone changed the question from "approximation by *any* rational" to "approximation by rationals whose denominators are powers of a fixed base". There the generic exponent is 1, not 2, and the conjecture was suddenly not at the wall but twice past it.

**What was proved.** Yin-Kai Yu, *The base-b irrationality exponent of π is one* (arXiv:2612.06532), building on the OpenAI interpolation theorem for μ(π) = 2, proves that for every base b ≥ 2 and ν > 1, |π − p/bⁿ| > b^{−nν} for all large n. Consequences used here:

- **S-smooth bound.** |π − p/q| > q^{−1−ε} for all large q with prime factors in a fixed finite set.
- **No long constant blocks.** For every ε > 0, the base-b digits of π from position n to ⌊(1+ε)n⌋ cannot all be equal, once n is large.

The conjecture has a block of 2ᵏ sevens starting at position about 2ᵏ, a block of length about n at position n. That is the case ε = 1/2 of the second statement.

**What I checked, concretely.**

1. I read the paper and followed the §5 deductions by hand.
2. I installed Lean 4.36.0 and Mathlib (pinned to the commit in the repo's `lake-manifest.json`) and compiled the entire repo: 19,994 jobs, 0 errors, no `sorry`.
3. `#print axioms` on the headline theorems (`base_exponent`, `power_bound`, `smooth_bound`, `prime_support_bound`, `pi_no_constant_digit_block`, `pi_change_density`) shows only `propext`, `Classical.choice`, `Quot.sound`. This includes the imported interpolation theorem, which the repo formalizes.
4. I wrote `SixSeven.lean` with the original definitions verbatim (`hexDigit`, `sixStart`, `sevenStart`, `SixSevenTail`, `SixSevenConjecture`) and proved

```lean
theorem not_sixSeven : ¬ SixSevenConjecture
```

It compiles against the repo, with axioms `[propext, Classical.choice, Quot.sound]`. The proof is short:

- Closed form: `2·sixStart k + 2 = k(k+1) + 2^(k+1)`.
- With n = N + sevenStart k, we get n ≤ 2^{k+1} for large k, and all digits at positions n, …, n + 2ᵏ − 1 are 7.
- The library's `pi_no_constant_digit_block` (ε = 1/2) says no constant block of length ⌊1.5n⌋ − n ≤ n/2 ≤ 2ᵏ starts at n for large n. Contradiction.
- A lemma `hexDigit (n+1) = fractionalDigit π 16 n` connects the original statement to the library's digit definition.

**What this does and doesn't establish.** It is a machine-checked disproof from Lean's three standard axioms, but it rests on Yu's formalization, which includes the OpenAI interpolation theorem. Lean accepted all of that. The remaining trust is that the library's definitions mean what they say; I proved the bridge to your definitions explicitly. The theorem is ineffective: it says "for large n" and gives no value of N.

### The upshot for the earlier sections

- **§6.1–6.3, 9.** These argued that the conjecture lay "five units of exponent" beyond what was provable. That framing assumed one needed an S-unit bound *below 2*. The actual proof gets there via a different quantity, the base-b exponent, which is 1 for generic reals and only 2 for general denominators, so the gap closed from the other side.
- **§7 (digit hierarchy).** Unchanged. It is still open whether π has a third hex digit infinitely often.

### The new goalpost

Yu's theorem kills tails with constant runs of length ≥ εn infinitely often. It does **not** kill sparse exceptions with gap/position ratio → 0. So the next joke conjecture:

> After a finite prefix of length N, the n-th hex digit after it (n ≥ 1) is **6 if n is a perfect square and 7 otherwise.**

Read as a string it starts `6 77 6 7777 6 777777 6 …` (after the m-th six come 2m sevens). As a number: π = (M + C′)/16ᴺ with

> C′ = 7/15 − Σ_{m≥1} 16^{−m²} = 7/15 − (θ(1/16) − 1)/2, where θ(q) = Σ_{m∈ℤ} q^{m²}.

Why it survives: run length 2m at position m² has ratio ≈ 2/√n → 0; the digit-change count up to N is ≈ 2√N ≫ log N; the approximation exponent from truncating before an exception tends to 1. Nothing proved so far touches it, and I would bet strongly it's false.

### Updated status ladder

| Claim about the hex tail of π | Status |
|---|---|
| Eventually periodic / all 7s | Refuted (π irrational) |
| Runs of one digit of length ≥ εn infinitely often (includes the original 6–7 conjecture) | **Refuted** (Yu + Lean) |
| Sparse exceptions to a constant digit, gaps o(n) (e.g. 6s at the squares) | **Open**, new goalpost |
| Any tail over two digits (⇔ no third digit infinitely often) | **Open**; Mahler's problem even for algebraics |
| Disjunctive / normal | **Open** |

The squares conjecture and the three-digit question differ by a structural jump, not a degree. Diophantine bounds detect repetition. A generic tail over {6,7} with positive entropy has none, its set has Hausdorff dimension 1/4, and the typical member has base-16 exponent 1.

*(Provenance of the Lean artifact: `SixSeven.lean`, compiled against the repository `YinkaiYu/pi-base-b-irrationality-exponent` with Lean 4.36.0.)*
