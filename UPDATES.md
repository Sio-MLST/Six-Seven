# Updates

Newest first.

## Update 1 (12 Dec 2026): the first joke fell

The first joke said that after some point the digits of π read 6, 7, 66, 77, 666, 7777, and so on. It is refuted in Lean, in every base: [`not_sixSeven`](SixSeven/Refutation.lean) for hex, `not_sixSeven_decimal` for decimal.

The key input is Yin-Kai Yu's theorem ([arXiv:2612.06532](https://arxiv.org/abs/2612.06532)), building on OpenAI's result that π's irrationality exponent is 2. Far enough out, it rules out any run of one digit that is a fixed fraction of the position, and the joke's runs of sevens are about half. Both papers are new and not yet refereed; their proofs are formalized in Lean, and ours builds on that.

Next: sixes at the perfect cubes, then at the perfect squares. Their runs of sevens are a vanishing fraction of the position, so they need a sharper version of Yu's theorem. Every statement is now posed in both decimal and hex. See the [ladders](README.md#the-ladders).
