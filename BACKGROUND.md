# Background

## Digit runs are approximations

Write π in base b. If the digits at positions n+1 to n+L are all equal to d, cut π off after position n and repeat d forever. The result is a fraction with denominator (b−1)·bⁿ, within b^(−(n+L)) of π. So a run of length L at position n is a rational approximation of exponent about 1 + L/n.

## What is known about approximating π

| Result | Says |
|---|---|
| Dirichlet | any irrational has infinitely many approximations of exponent 2 |
| Zeilberger–Zudilin (2020) | π has only finitely many of any exponent above 7.1033 |
| OpenAI (2026, not yet refereed) | π has only finitely many of any exponent above 2 |
| Yu (2026, not yet refereed) | with denominators bⁿ, π has only finitely many of any exponent above 1 |
| Yu, *Ridout's theorem for π* (2026, not yet refereed) | with prime parts of p and q weighted in, \|π − p/q\| > s_P(\|p\|)·s_D(q)/q^(2+ε); consequence: π has at least (2−δ)k distinct length-k factors for infinitely many k, in every base |

Yu's result: for every ν > 1, |π − p/bⁿ| > b^(−nν) for all large n. As a consequence, for every ε > 0, far enough out no run of one digit has length εn at position n. This refutes the first joke, whose runs of sevens have length about n/2. The result is ineffective: it gives no explicit "far enough".

## What Ladder 1 needs

In every open rung of Ladder 1 the runs have length L(n) with L(n)/n → 0, so they give exponent 1 + o(1), which Yu's theorem does not exclude. Refuting a rung needs, roughly, that for all large n no fraction with denominator (b−1)·bⁿ lies within b^(−n−L(n)) of π: L(n) about 3n^(2/3) for the cubes, 2n^(1/2) for the squares. Sparser exceptions need a weaker bound.

## What Ladder 2 needs

A tail that mixes two digits without long runs gives no good approximations, so Ladder 1's methods, as they stand, say nothing about it. A method that does is the thing to find. The numbers whose digits eventually use only two values form a set of Hausdorff dimension log 2 / log b, which has measure zero, but π could still be one of them as far as anyone has proved. The rungs, in increasing strength:

1. At least three digits occur infinitely often.
2. Every digit occurs infinitely often.
3. Every finite word occurs: π is disjunctive.
4. Every digit has frequency 1/b: π is simply normal.
5. Every word of length ℓ has frequency b^(−ℓ), for every ℓ: π is normal.

Normal implies disjunctive, not conversely: every word can occur while one digit takes half of all positions. Rung 1 is open even for algebraic irrationals such as √2, where it is a question of Mahler. Normality of π in base 2, and so in base 16, would follow from Bailey and Crandall's Hypothesis A on BBP-type constants, which is also open.

## Why hex is offered

The BBP formula, π = Σₖ 16^(−k) (4/(8k+1) − 2/(8k+4) − 1/(8k+5) − 1/(8k+6)), computes the n-th hex digit of π without the earlier ones. It describes the hex digits as the orbit of a simple map, x ↦ 16x + (small rational) mod 1, which is a possible route to Ladder 2. No such formula is known in base 10. Ladder 1 and the first joke do not depend on the base.

## Noted: a subspace theorem that allows π

OpenAI's release of 12 Dec 2026 includes a subspace theorem, proved in Lean, whose coefficients at infinity may lie in a field containing π (`OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`). We don't necessarily see yet what it would help us refute.

## References

- Yin-Kai Yu, *The base-b irrationality exponent of π is one*, arXiv:2612.06532.
- Yin-Kai Yu, *Ridout's theorem for π*, arXiv:2612.11441.
- OpenAI, `openai/math`, release of 12 Dec 2026 (family 382, Lean statement `CurvePeriodSubspace.lean`).
- OpenAI, *The irrationality exponent of π is 2*, preprint, 24 Sep 2026 (Yu cites `openai/math` revision `3344da59991ed94f9ba711217b29c1d760badfa6`).
- D. Zeilberger and W. Zudilin, *The irrationality measure of π is at most 7.103205334137…*, arXiv:1912.06345.
- D. H. Bailey and R. E. Crandall, *On the random character of fundamental constant expansions*, Experiment. Math. 10 (2001).
- J. C. Lagarias, *On the normality of arithmetical constants*, arXiv:math/0101055.
- B. Adamczewski and Y. Bugeaud, *On the complexity of algebraic numbers I*, Ann. of Math. 165 (2007).
