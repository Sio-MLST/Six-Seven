import SixSeven.Defs

/-!
# The ladders

Open statements, each posed in base 10 (`_dec`) and base 16 (`_hex`). The two bases are separate
conjectures; refuting either one counts. A solution replaces a `sorry` with a proof.
-/

namespace SixSeven

/-! ### Ladder 1: all sevens, with a six at each position in `E` -/

/-- Sixes at the perfect cubes. -/
theorem cubes_dec : ¬ SparseTail 10 (fun n => ∃ m : ℕ, n = m ^ 3) := by sorry
theorem cubes_hex : ¬ SparseTail 16 (fun n => ∃ m : ℕ, n = m ^ 3) := by sorry

/-- Sixes at the perfect squares. -/
theorem squares_dec : ¬ SparseTail 10 (fun n => ∃ m : ℕ, n = m ^ 2) := by sorry
theorem squares_hex : ¬ SparseTail 16 (fun n => ∃ m : ℕ, n = m ^ 2) := by sorry

/-- Sixes at `⌊m^(3/2)⌋`: runs of sevens about `n^(1/3)` long. -/
theorem three_halves_dec :
    ¬ SparseTail 10 (fun n => ∃ m : ℕ, n = ⌊(m : ℝ) ^ (3 / 2 : ℝ)⌋₊) := by sorry
theorem three_halves_hex :
    ¬ SparseTail 16 (fun n => ∃ m : ℕ, n = ⌊(m : ℝ) ^ (3 / 2 : ℝ)⌋₊) := by sorry

/-- Sixes at `m * (⌊log₂ (m+1)⌋ + 1)`: runs of sevens about `log n` long. -/
theorem log_gaps_dec :
    ¬ SparseTail 10 (fun n => ∃ m : ℕ, n = m * (Nat.log 2 (m + 1) + 1)) := by sorry
theorem log_gaps_hex :
    ¬ SparseTail 16 (fun n => ∃ m : ℕ, n = m * (Nat.log 2 (m + 1) + 1)) := by sorry

/-! ### Ladder 2: which digits and words occur -/

/-- Refuted by: at least three digits occur infinitely often. -/
theorem three_digits_dec : ¬ FewDigits 10 2 := by sorry
theorem three_digits_hex : ¬ FewDigits 16 2 := by sorry

/-- Refuted by: every digit occurs infinitely often. -/
theorem every_digit_dec : ¬ MissingDigit 10 := by sorry
theorem every_digit_hex : ¬ MissingDigit 16 := by sorry

/-- Refuted by: π is disjunctive (every finite word occurs). -/
theorem disjunctive_dec : ¬ NotDisjunctive 10 := by sorry
theorem disjunctive_hex : ¬ NotDisjunctive 16 := by sorry

/-- Refuted by: π is simply normal (every digit has frequency `1/b`). -/
theorem simply_normal_dec : ¬ NotNormalOfOrder 10 1 := by sorry
theorem simply_normal_hex : ¬ NotNormalOfOrder 16 1 := by sorry

/-- Refuted by: π is normal (every word of length `ℓ` has frequency `b^(-ℓ)`). -/
theorem normal_dec : ¬ NotNormal 10 := by sorry
theorem normal_hex : ¬ NotNormal 16 := by sorry

end SixSeven
