# Background

What you need to know to work on the ladder, in one page.

## Digits are approximations

Suppose the hex digits of π at positions n+1 to n+L are all the same digit d. Truncating at n and repeating d gives a rational with denominator about 16ⁿ·15, within 16^(−(n+L)) of π. So a long run is an unusually good rational approximation, with exponent about 1 + L/n.

Every rung on the sparse-exception axis is a statement about how large L/n can get. The other rungs are about which digits or words appear at all.

## What is known about approximating π

| Result | Says |
|---|---|
| Dirichlet | exponent 2 is attained infinitely often, for any irrational |
| Roth, Ridout | for algebraic irrationals, exponent 2 is the limit; with denominators built from fixed primes, exponent 1 |
| Zeilberger–Zudilin (2020) | for π, general exponent ≤ 7.1032 |
| OpenAI (2026, unrefereed) | general exponent = 2 |
| Yu (2026, unrefereed, Lean) | with denominators bⁿ, exponent = 1 |

Yu's last line disproves the original conjecture. It says |π − p/bⁿ| > b^(−nν) for every ν > 1 and all large n, so no constant digit run can have length εn at position n. It is ineffective: there is no explicit "large n".

## Why the new theorem does not reach the squares

Runs of length about 2√n have L/n → 0. They give exponent 1 + o(1), which Yu's bound with a fixed ν > 1 says nothing about. Killing it needs a quantitative version, roughly |π − p/16ⁿ| > 16^(−n−c√n) for some c < 2. Each lower rung needs a stronger error term still.

## Why the digit-statistics rungs are different

A generic tail over a small alphabet has no long runs, so approximation exponents do not see it. The set of tails using only two digits has Hausdorff dimension 1/4. Ruling these out means proving that π is digit-rich:

1. At least 3 digits occur infinitely often.
2. Every digit occurs infinitely often.
3. Every word occurs (disjunctive).
4. Every word has frequency 16^(−ℓ) (normal).

Disjunctive only asks that every word appears somewhere; normal asks that each appears with the frequency of random digits. Normal implies disjunctive, not conversely: every word can appear while one digit takes half the positions.

Item 1 is open for π, and for algebraic irrationals it is Mahler's problem. Normality of π would follow from Bailey–Crandall's Hypothesis A on BBP-type numbers, which is open.

## BBP, briefly

π = Σ 16^(−k) (4/(8k+1) − 2/(8k+4) − 1/(8k+5) − 1/(8k+6)).

This gives the n-th hex digit without the earlier ones, so hex is where we know most about π's digits. The refutation does not use it, and the original conjecture is false in every base (`SixSeven/Decimal.lean`). Writing the digits as an orbit of x ↦ 16x + (small rational) mod 1 gives a clean dynamical picture. We do not know how to extract a contradiction from it, but it is a candidate route to the digit rungs.

## References

- Yin-Kai Yu, *The base-b irrationality exponent of π is one*, arXiv:2612.06532.
- OpenAI, *The irrationality exponent of π is 2*, preprint, 24 Sep 2026 (Yu cites `openai/math` revision `3344da59991ed94f9ba711217b29c1d760badfa6`).
- Zeilberger–Zudilin, arXiv:1912.06345.
- Bailey–Crandall, *On the random character of fundamental constant expansions*, Experiment. Math. 10 (2001). Lagarias, arXiv:math/0101055.
- Adamczewski–Bugeaud, *On the complexity of algebraic numbers I*, Ann. of Math. 165 (2007).
