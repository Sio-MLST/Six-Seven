# Dependencies

| Component | Pin |
|---|---|
| Lean | `v4.36.0` (`lean-toolchain`) |
| Yu's formalization (`piPower`) | [`YinkaiYu/pi-base-b-irrationality-exponent`](https://github.com/YinkaiYu/pi-base-b-irrationality-exponent) @ `9b4e21975e43765af5216efa79ad3649b7512a94` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, pulled in through Yu's repo |

`lake update` resolves all of this from `lakefile.lean` and `lake-manifest.json`. Mathlib's prebuilt cache comes from `cache.mathlib.org`; if your network blocks it, Mathlib builds from source and takes hours.

## What we use

`SixSeven/Refutation.lean` imports `Main` from Yu's library and uses `PiPower.pi_no_constant_digit_block` and `PiPower.fractionalDigit` (see the proof for the exact statements). That theorem's proof lives in Yu's library, which vendors OpenAI's interpolation formalization as `OAI.*`.

## What to trust

- The Lean build is the check. `lake build` should print `SixSeven.not_sixSeven depends on axioms: [propext, Classical.choice, Quot.sound]`.
- Yu's paper and the OpenAI preprint are unrefereed and AI-assisted. If either formalization is flawed, `not_sixSeven` falls with it.
- The proof is ineffective: it gives "for large n", no explicit bound.

To check it yourself: `grep -rnE "\bsorry\b|^\s*axiom\b|native_decide" .lake/packages/piPower/lean` (empty at the pinned commit), and `#print axioms PiPower.pi_no_constant_digit_block`.

Sources: Yu, arXiv:2612.06532. OpenAI, *The irrationality exponent of π is 2* (24 Sep 2026; Yu cites `openai/math` revision `3344da59991ed94f9ba711217b29c1d760badfa6`).
