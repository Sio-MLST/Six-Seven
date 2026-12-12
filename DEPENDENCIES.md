# Dependencies

Everything the Lean code relies on, pinned and linkable. If a link is dead or a hash differs, please open an issue.

## Toolchain and libraries

| What | Pin | Where |
|---|---|---|
| Lean 4 | `v4.36.0` (`lean-toolchain`) | https://github.com/leanprover/lean4/releases/tag/v4.36.0 |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | https://github.com/leanprover-community/mathlib4 (pulled transitively via Yu's repo; see `lake-manifest.json`) |
| Yu's formalization (`piPower`) | `9b4e21975e43765af5216efa79ad3649b7512a94` | https://github.com/YinkaiYu/pi-base-b-irrationality-exponent |

Mathlib's prebuilt cache is served from `cache.mathlib.org`. In a sandbox with an outbound allowlist, add that host before `lake exe cache get`, otherwise Mathlib builds from source (hours).

## What `SixSeven/Refutation.lean` actually imports

It imports the module `Main` of Yu's library and uses one theorem from it:

```
PiPower.pi_no_constant_digit_block (b : ℕ) (hb : 2 ≤ b) {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ n in atTop, ¬ ∀ j < ⌊(1+ε)*n⌋₊ - n,
    fractionalDigit Real.pi b (n+j) = fractionalDigit Real.pi b n
```

and `PiPower.fractionalDigit` / `PiPower.fractionalDigit_bounds`. The proof of that theorem lives in Yu's library, which in turn depends on a vendored copy of OpenAI's formalization (`lean/OAI/…` inside Yu's repo, namespace `OAI.NumberTheory.PiExponent`).

## The mathematics behind it (papers, unrefereed)

| Item | Reference |
|---|---|
| Base-b irrationality exponent of π is 1; S-smooth bounds; digit changes | Yin-Kai Yu, arXiv:2612.06532 (Dec 2026). Paper source and Lean in the repo above. |
| Upstream: μ(π) = 2 via separated-weight interpolation (the paper's Theorem 2.1 input) | OpenAI, *The irrationality exponent of π is 2*, 24 Sep 2026; Yu cites GitHub revision `3344da59991ed94f9ba711217b29c1d760badfa6` of `openai/math`. |
| Companion preprint (not used here) | Yin-Kai Yu, *Ridout's theorem for π*, arXiv:2612.11441 |
| Classical record μ(π) ≤ 7.1032… | Zeilberger–Zudilin, Mosc. J. Comb. Number Theory 9 (2020); arXiv:1912.06345 |

Both 2026 papers are AI-assisted and not peer-reviewed. The Lean code is the check, not the prose. Yu's own declaration is in §1.4 of the paper.

## How to verify the trust base yourself

1. `lake build` completes with no errors.
2. `#print axioms PiPower.pi_no_constant_digit_block` and `#print axioms SixSeven.not_sixSeven` show only `propext`, `Classical.choice`, `Quot.sound`. (`SixSeven/Refutation.lean` prints the second.)
3. `grep -rnE "\bsorry\b|^\s*axiom\b|native_decide" .lake/packages/piPower/lean` finds nothing (this was true at the pinned commit).
4. Check that `fractionalDigit` means the digit you think it does: `fractionalDigit x b k = ⌊b^(k+1) x⌋ - b ⌊b^k x⌋`, and `SixSeven.hex_eq_frac` ties it to `hexDigit`.

## Known limitations

- The refutation is **ineffective**: it says "for all large n" and gives no bound.
- It depends on unrefereed work. If Yu's or OpenAI's formalization turns out to have an issue, `not_sixSeven` falls with it.
