import Main
import SixSeven.Defs

/-!
# The original joke is false, in every base

Uses `PiPower.pi_no_constant_digit_block` from Yu's formalization (pinned in `lakefile.lean`):
for every `ε > 0` and base `b ≥ 2`, the digits from position `n` to `⌊(1+ε)n⌋` are not all equal,
for large `n`. The joke has a constant block of `2^k` sevens starting at a position `n ≤ 2^(k+1)`.
-/

open Filter

namespace SixSeven

lemma sixStart_succ (k : ℕ) : sixStart (k + 1) = sixStart k + (k + 1 + 2 ^ k) := by
  simp [sixStart, Finset.sum_range_succ]

lemma sixStart_closed (k : ℕ) : 2 * sixStart k + 2 = k * (k + 1) + 2 ^ (k + 1) := by
  induction k with
  | zero => simp [sixStart]
  | succ k ih =>
    rw [sixStart_succ]
    have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have h2 : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
    rw [h2]
    rw [h1] at ih
    nlinarith [ih]

lemma cube_le_two_pow (k : ℕ) (hk : 10 ≤ k) : k ^ 3 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h10 : 10 * (k * k) ≤ k * k * k := by nlinarith [Nat.mul_le_mul_right (k * k) hk]
    have : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by nlinarith [h10, hk]
    calc (k + 1) ^ 3 ≤ 2 * k ^ 3 := this
      _ ≤ 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring

lemma base_eq_frac (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    (digit b (n + 1) : ℤ) = PiPower.fractionalDigit Real.pi b n := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hb2 := PiPower.fractionalDigit_bounds Real.pi hb n
  unfold PiPower.fractionalDigit at hb2 ⊢
  have hpos : (0:ℝ) ≤ (b:ℝ) ^ (n + 1) * Real.pi := by positivity
  have hcast : ((⌊(b:ℝ) ^ (n + 1) * Real.pi⌋₊ : ℕ) : ℤ) = ⌊(b:ℝ) ^ (n + 1) * Real.pi⌋ :=
    Int.natCast_floor_eq_floor hpos
  unfold digit
  push_cast [Int.natCast_mod]
  rw [hcast]
  generalize ⌊(b:ℝ) ^ (n + 1) * Real.pi⌋ = F at *
  generalize ⌊(b:ℝ) ^ n * Real.pi⌋ = G at *
  have key : (F - (b:ℤ) * G) + (b:ℤ) * G = F := by ring
  conv_lhs => rw [← key]
  rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hb2.1 hb2.2]

theorem not_sixSevenTail (b : ℕ) (hb : 2 ≤ b) : ¬ SixSevenTail b := by
  rintro ⟨N, h⟩
  have hev := PiPower.pi_no_constant_digit_block b hb (ε := (1 / 2 : ℝ)) (by norm_num)
  rw [eventually_atTop] at hev
  obtain ⟨n0, hn0⟩ := hev
  set k : ℕ := max (max 10 (N + 2)) n0 with hkdef
  have hk10 : 10 ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hkN : N + 2 ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hclosed := sixStart_closed k
  have hcube := cube_le_two_pow k hk10
  have hlt : k < 2 ^ k := Nat.lt_two_pow_self
  set n : ℕ := N + sevenStart k with hn
  have hsev : sevenStart k = sixStart k + (k + 1) := rfl
  have hn_ge : n0 ≤ n := by
    have : k ≤ sixStart k := by
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      nlinarith [hclosed, hlt, h2]
    have hkn0 : n0 ≤ k := le_max_right _ _
    omega
  have hn_le : n ≤ 2 ^ (k + 1) := by
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hk3 : k * k * k ≤ 2 ^ k := by simpa [pow_succ, mul_assoc] using hcube
    have hkk : k * (k + 1) + 2 * N + 4 * k ≤ 2 * (k * k * k) := by
      nlinarith [hkN, hk10]
    rw [hn, hsev]
    nlinarith [hclosed, h2, hk3, hkk]
  have h7 : ∀ j, j < 2 ^ k → PiPower.fractionalDigit Real.pi b (n + j) = 7 := by
    intro j hj
    have h1 := (h k j).2 hj
    have e := base_eq_frac b hb (N + sevenStart k + j)
    rw [h1] at e
    exact_mod_cast e.symm
  apply hn0 n hn_ge
  intro j hj
  have hj' : j + n < ⌊(1 + (1 / 2 : ℝ)) * (n : ℝ)⌋₊ := by omega
  have hreal : ((j + n : ℕ) : ℝ) < (1 + 1 / 2) * (n : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast hj')
      (Nat.floor_le (by positivity))
  have h2j : 2 * j < n := by
    have : (2 * (j : ℝ)) < n := by push_cast at hreal; linarith
    exact_mod_cast this
  have hjk : j < 2 ^ k := by
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  have h0 : 0 < 2 ^ k := by positivity
  rw [h7 j hjk]
  have := h7 0 h0
  simpa using this.symm

/-- The original challenge: false. -/
theorem not_sixSeven : ¬ SixSevenConjecture := by
  rintro ⟨N, h⟩
  exact not_sixSevenTail 16 (by norm_num) ⟨N, fun k j => by simpa [hexDigit_eq] using h k j⟩

/-- The same joke in decimal: false. -/
theorem not_sixSeven_decimal : ¬ SixSevenTail 10 := not_sixSevenTail 10 (by norm_num)

end SixSeven

#print axioms SixSeven.not_sixSeven
#print axioms SixSeven.not_sixSeven_decimal
