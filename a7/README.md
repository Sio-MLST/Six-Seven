# A7: no Sturmian tail

`A7.lean` proves, in every base `b ≥ 2`, that after no finite prefix are the digits of π a
letter-to-letter coding of a mechanical word (a rotation word, Sturmian when the slope is irrational):

```lean
theorem A7.not_mechanical_tail (b : ℕ) (hb : 2 ≤ b) (α ρ : ℝ) (f : ℤ → ℕ) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, digit b (N + n + 1) = f (mech α ρ n)

theorem A7.not_sturmianTail (b : ℕ) (hb : 2 ≤ b) (α ρ : ℝ) : ¬ SturmianTail b α ρ
```

`SturmianTail b α ρ`: after a prefix, the digit is 6 where `⌊(n+1)α+ρ⌋ − ⌊nα+ρ⌋ = 1` and 7 elsewhere.
`digit` uses the convention of `SixSeven.Defs.digit` (position 1 is the first digit).

## What it proves, and what it rests on

- Proved here, from Mathlib only: a mechanical word has at most `k+1` distinct factors of length `k`,
  so a coded tail has at most `N+k+1`.
- Imported: `PiBlocks.pi_complexity_two` from Yu's Lean development of *Ridout's theorem for π*
  (arXiv:2612.11441, Theorem 1.3): for every `δ > 0`, π has more than `(2−δ)k` distinct length-`k`
  factors for infinitely many `k`. That paper is unrefereed and largely AI-produced; its Lean
  formalization is what this file trusts. Like the first joke's refutation, it is ineffective.
- Axioms: `[propext, Classical.choice, Quot.sound]`, no `sorry`.

## Verified how

Checked against `YinkaiYu/pi-ridout-theorem` at `cd15c3cb954bcfae74d765b29ef142d2dbb22352`
(Lean 4.36.0, Mathlib `fc4f59e5`):

```bash
git clone https://github.com/YinkaiYu/pi-ridout-theorem && cd pi-ridout-theorem
git checkout cd15c3cb954bcfae74d765b29ef142d2dbb22352
lake exe cache get && lake build BlocksPi DigitSemantics   # about 20,000 jobs
lake env lean /path/to/A7.lean                              # prints the two axiom lines
```

The `lakefile.lean` in this folder (a package requiring the library at that revision) was written
for convenience and has not been built; the procedure above is the one that was run.
