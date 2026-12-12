import SixSeven.Defs

/-!
# The Goalpost Ladder

Statements only.  Each theorem below is `sorry` (open).  A solution replaces the `sorry` with a
proof that compiles and whose `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`.
See README.md for the commitment to move the goalpost when a rung is killed.
-/

namespace SixSeven

/-! ### Axis A rungs (exceptions get denser as you go down) -/

/-- Rung A3 (current goalpost): sixes exactly at the perfect squares. -/
theorem rungA_squares : ¬ SparseTail (fun n => ∃ m : ℕ, n = m ^ 2) := by
  sorry

/-- Rung A2: sixes exactly at the perfect cubes (gaps ~ n^(2/3)). -/
theorem rungA_cubes : ¬ SparseTail (fun n => ∃ m : ℕ, n = m ^ 3) := by
  sorry

/-- Rung A4: sixes at ⌊m^(3/2)⌋ (gaps ~ n^(1/3)). -/
theorem rungA_three_halves :
    ¬ SparseTail (fun n => ∃ m : ℕ, n = ⌊(m : ℝ) ^ (3 / 2 : ℝ)⌋₊) := by
  sorry

/-- Rung A5: sixes at m * (⌊log₂ (m+1)⌋ + 1) (gaps ~ log n). -/
theorem rungA_log_gaps :
    ¬ SparseTail (fun n => ∃ m : ℕ, n = m * (Nat.log 2 (m + 1) + 1)) := by
  sorry

/-! ### Axis B rungs (shrinking the allowed alphabet) -/

/-- Rung B2: only digits 6 and 7 eventually. Equivalent to "a third digit occurs infinitely often". -/
theorem rungB_two_digits : ¬ OnlyDigits {6, 7} := by
  sorry

/-- Rung B15: eventually the digit 3 never appears. -/
theorem rungB_no_three : ¬ OnlyDigits (Finset.range 16 |>.erase 3) := by
  sorry

/-- Rung B_k with k = 2 (general form): at most two digits occur infinitely often.
Killed iff a third digit occurs infinitely often. -/
theorem rungB_few_digits_two : ¬ FewDigits 2 := by
  sorry

/-! ### Axis C rungs (words and digits that fail to recur) -/

/-- Rung C1: some digit occurs only finitely often. Killed iff every digit occurs infinitely often. -/
theorem rungC1_missing_digit : ¬ MissesWordEventually 1 := by
  sorry

/-- Rung C2: some 2-letter word occurs only finitely often. -/
theorem rungC2_missing_pair : ¬ MissesWordEventually 2 := by
  sorry

/-- Rung ND: some finite word never occurs. Killed iff π is disjunctive in base 16. -/
theorem rungND_not_disjunctive : ¬ NotDisjunctive := by
  sorry

/-! ### Axis N rungs (frequencies) -/

/-- Rung N1: π is not simply normal in base 16. Killed iff every digit has frequency 1/16. -/
theorem rungN1_not_simply_normal : ¬ NotNormalOfOrder 1 := by
  sorry

/-- Rung NN: π is not normal in base 16 (Borel normality). -/
theorem rungNN_not_normal : ¬ NotNormal := by
  sorry

end SixSeven
