# Updates

Newest first.

## Update 1 (12 Dec 2026): the first goalpost fell

The original conjecture said that after some point, the hex digits of π read 6, 7, 66, 77, 666, 7777, and so on. It is now refuted in Lean: [`not_sixSeven`](SixSeven/Refutation.lean), and in any base, including decimal: [`not_sixSeven_decimal`](SixSeven/Decimal.lean).

**What moved the needle.** Yin-Kai Yu, *The base-b irrationality exponent of π is one* ([arXiv:2612.06532](https://arxiv.org/abs/2612.06532)), building on OpenAI's result that π's irrationality exponent is 2. Yu shows that fractions whose denominator is a power of the base cannot approximate π unusually well. A run of one digit as long as a fixed fraction of the position would be such an approximation, and the conjecture's runs of sevens are about half the position. Both papers are new and not yet refereed; their proofs are formalized in Lean, and our proof builds on that formalization.

**The goalpost moves.** Now the conjecture is: after some point, the n-th hex digit of π is 6 if n is a perfect square, and 7 otherwise. Its runs of sevens grow like twice the square root of the position, too short for Yu's theorem. Killing it needs a sharper, quantitative version. Easier stepping stones come first in the [ladder](README.md#the-ladder): sixes at gaps of about n/log n, or at the cubes.

**Other paths.** The first goalpost fell sooner than we expected, and the ladder is only our guess. If you see a conjecture whose refutation would teach us something about π's digits, propose it.
