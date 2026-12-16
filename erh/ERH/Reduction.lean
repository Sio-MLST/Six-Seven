import ERH.BBP
import SixSeven.Defs

/-!
# From the BBP split to the digit statements

`digit 16 (n+1) = ⌊16 · fract (S n + T n)⌋`, with `0 < T n ≤ 1/(n+1)` (see `ERH.BBP`).
So a statement about how `fract (S n)` visits the unit interval turns into a statement
about hexadecimal digits of π.
-/

open Real

namespace ERH

open ERH.BBP SixSeven

/-- Exactly what `every_digit_hex` needs: for each digit `d`, `fract (S n)` lands in the
bucket `(d/16, d/16 + 1/32)` for arbitrarily large `n`. (Not density of `fract (S n)`.) -/
def HitsEveryBucket : Prop :=
  ∀ d : ℕ, d < 16 → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    (d : ℝ) / 16 < Int.fract (S n) ∧ Int.fract (S n) < (d : ℝ) / 16 + 1 / 32

/-- Exactly what `three_digits_hex` needs: for every pair `a, b`, some third bucket is hit
for arbitrarily large `n`. -/
def HitsThirdBucket : Prop :=
  ∀ a b : ℕ, ∀ N : ℕ, ∃ n d : ℕ, N ≤ n ∧ d < 16 ∧ d ≠ a ∧ d ≠ b ∧
    (d : ℝ) / 16 < Int.fract (S n) ∧ Int.fract (S n) < (d : ℝ) / 16 + 1 / 32

/-- BBP's finite part obeys the shift recurrence `S (n+1) = 16 · S n + c (n+1)`. -/
lemma S_succ (n : ℕ) : S (n + 1) = 16 * S n + c (n + 1) := by
  unfold S
  rw [Finset.sum_range_succ, Finset.mul_sum]
  simp only [Nat.sub_self, pow_zero, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]
  ring

/-- Consequently `fract (S (n+1)) = fract (16 · fract (S n) + c (n+1))`. -/
lemma fract_S_succ (n : ℕ) :
    Int.fract (S (n + 1)) = Int.fract (16 * Int.fract (S n) + c (n + 1)) := by
  rw [S_succ, Int.fract_eq_fract]
  refine ⟨16 * ⌊S n⌋, ?_⟩
  have := Int.floor_add_fract (S n)
  push_cast
  linarith

lemma digit_succ (n : ℕ) :
    digit 16 (n + 1) = ⌊16 * Int.fract (S n + T n)⌋₊ := by
  have := ERH.BBP.hexDigit_eq n
  simpa [digit] using this

/-- If `fract (S n)` lies in `(d/16, d/16 + 1/32)` and `n ≥ 31`, the digit at position `n+1` is `d`. -/
lemma digit_eq_of_mem {n d : ℕ} (hn : 31 ≤ n) (hd : d < 16)
    (h1 : (d : ℝ) / 16 < Int.fract (S n)) (h2 : Int.fract (S n) < (d : ℝ) / 16 + 1 / 32) :
    digit 16 (n + 1) = d := by
  rw [digit_succ]
  have hT0 := T_pos n
  have hT1 : T n ≤ 1 / 32 := by
    refine (T_le n).trans ?_
    have : (32 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (31 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact one_div_le_one_div_of_le (by norm_num) this
  have hdr : (d : ℝ) + 1 ≤ 16 := by exact_mod_cast hd
  have hf0 := Int.fract_nonneg (S n)
  set f := Int.fract (S n) with hf
  have hfT0 : 0 ≤ f + T n := by linarith
  have hfT1 : f + T n < 1 := by
    have : (d : ℝ) / 16 + 1 / 16 ≤ 1 := by linarith
    linarith
  have hfr : Int.fract (S n + T n) = f + T n := by
    rw [Int.fract_eq_iff]
    refine ⟨hfT0, hfT1, ⌊S n⌋, ?_⟩
    have := Int.floor_add_fract (S n)
    rw [hf]; linarith
  rw [hfr, Nat.floor_eq_iff (by positivity)]
  constructor
  · have : (d : ℝ) ≤ 16 * (f + T n) := by linarith
    exact_mod_cast this
  · push_cast
    linarith

/-- Ladder 2, hex: no digit is missing, given `HitsEveryBucket`. -/
theorem every_digit_hex_of (h : HitsEveryBucket) : ¬ MissingDigit 16 := by
  rintro ⟨d, hd, N, hN⟩
  obtain ⟨n, hn, h1, h2⟩ := h d hd (max N 31)
  exact hN (n + 1) (by omega) (digit_eq_of_mem (by omega) hd h1 h2)

/-- Ladder 2, hex: more than two digits occur, given `HitsThirdBucket`. -/
theorem three_digits_hex_of (h : HitsThirdBucket) : ¬ FewDigits 16 2 := by
  rintro ⟨A, hA, N, hN⟩
  have hab : ∃ a b : ℕ, A ⊆ {a, b} := by
    have : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
    rcases this with h0 | h1 | h2
    · exact ⟨0, 0, by simp [Finset.card_eq_zero.mp h0]⟩
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      exact ⟨x, x, by simp⟩
    · obtain ⟨x, y, -, rfl⟩ := Finset.card_eq_two.mp h2
      exact ⟨x, y, subset_refl _⟩
  obtain ⟨a, b, hAab⟩ := hab
  obtain ⟨n, d, hn, hd, hda, hdb, h1, h2⟩ := h a b (max N 31)
  have hdig := digit_eq_of_mem (by omega) hd h1 h2
  have := hAab (hN (n + 1) (by omega))
  rw [hdig] at this
  simp at this
  omega

end ERH

#print axioms ERH.every_digit_hex_of
#print axioms ERH.three_digits_hex_of

#print axioms ERH.fract_S_succ
