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

/-- `fract (S n)` visits every non-empty open subinterval of `[0,1]` for arbitrarily large `n`. -/
def SDense : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    a < Int.fract (S n) ∧ Int.fract (S n) < b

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

/-- Under `SDense`, every hexadecimal digit occurs at arbitrarily late positions. -/
theorem digit_occurs_late (h : SDense) (d : ℕ) (hd : d < 16) (N : ℕ) :
    ∃ m : ℕ, N < m ∧ digit 16 m = d := by
  have hd' : (d : ℝ) + 1 ≤ 16 := by exact_mod_cast hd
  obtain ⟨n, hn, h1, h2⟩ := h ((d : ℝ) / 16) ((d : ℝ) / 16 + 1 / 32) (by positivity)
    (by linarith) (by linarith) (max N 31)
  exact ⟨n + 1, by omega, digit_eq_of_mem (by omega) hd h1 h2⟩

/-- Ladder 2, hex: no digit is missing, given `SDense`. -/
theorem every_digit_hex_of_SDense (h : SDense) : ¬ MissingDigit 16 := by
  rintro ⟨d, hd, N, hN⟩
  obtain ⟨m, hm, hmd⟩ := digit_occurs_late h d hd N
  exact hN m hm hmd

/-- Ladder 2, hex: more than two digits occur, given `SDense`. -/
theorem three_digits_hex_of_SDense (h : SDense) : ¬ FewDigits 16 2 := by
  rintro ⟨A, hA, N, hN⟩
  have hmem : ∀ d : ℕ, d < 16 → d ∈ A := fun d hd => by
    obtain ⟨m, hm, hmd⟩ := digit_occurs_late h d hd N
    exact hmd ▸ hN m hm
  have : ({0, 1, 2} : Finset ℕ) ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact hmem _ (by norm_num)
  have := Finset.card_le_card this
  simp at this
  omega

end ERH

#print axioms ERH.every_digit_hex_of_SDense
#print axioms ERH.three_digits_hex_of_SDense
