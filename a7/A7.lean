import BlocksPi
import DigitSemantics

/-!
# Rung A7: no Sturmian tail

Refutes, in every base `b ≥ 2`, the joke that after a finite prefix the digits of π are a Sturmian
(more generally, mechanical) word over two digits, e.g. `6` at the positions where the word is 1 and
`7` elsewhere.

Input: Yu, *Ridout's theorem for π* (arXiv:2612.11441), Theorem 1.3, in its Lean form
`PiBlocks.pi_complexity_two` (π has about `2k` distinct length-`k` factors, infinitely often).
This file proves the other half: a mechanical word has at most `k+1` factors of length `k`
(`mech_factors`), hence any coded tail has at most `N+k+1` (`complexity_mech_tail`).

Main results: `A7.not_mechanical_tail` (any letter coding of any rotation word, any real `α, ρ`)
and `A7.not_sturmianTail` (the rung as stated).
-/

namespace A7

/-- Mechanical (rotation) word of slope `α` and intercept `ρ`: bit `n` is `⌊(n+1)α+ρ⌋ - ⌊nα+ρ⌋`.
For irrational `α ∈ (0,1)` these are exactly the Sturmian words. -/
noncomputable def mech (α ρ : ℝ) (n : ℕ) : ℤ := ⌊((n : ℝ) + 1) * α + ρ⌋ - ⌊(n : ℝ) * α + ρ⌋

/-- The set `S x` of indices `j ≤ k` at which `x + {jα}` has reached 1. -/
noncomputable def S (α : ℝ) (k : ℕ) (x : ℝ) : Finset ℕ :=
  (Finset.range (k + 1)).filter (fun j => 1 ≤ x + Int.fract ((j : ℝ) * α))

lemma S_mono (α : ℝ) (k : ℕ) {x x' : ℝ} (h : x ≤ x') : S α k x ⊆ S α k x' := by
  intro j hj
  simp only [S, Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, by linarith [hj.2]⟩

lemma zero_notMem_S (α : ℝ) (k : ℕ) {x : ℝ} (hx : x < 1) : 0 ∉ S α k x := by
  simp [S, hx]

lemma card_S_le (α : ℝ) (k : ℕ) {x : ℝ} (hx : x < 1) : (S α k x).card ≤ k := by
  have hsub : S α k x ⊆ (Finset.range (k + 1)).erase 0 := by
    intro j hj
    have h0 : j ≠ 0 := fun h => zero_notMem_S α k hx (h ▸ hj)
    exact Finset.mem_erase.2 ⟨h0, (Finset.mem_filter.1 hj).1⟩
  have := Finset.card_le_card hsub
  simpa using this

lemma S_eq_of_card_eq (α : ℝ) (k : ℕ) {x x' : ℝ} (h : (S α k x).card = (S α k x').card) :
    S α k x = S α k x' := by
  rcases le_total x x' with hle | hle
  · exact Finset.eq_of_subset_of_card_le (S_mono α k hle) (le_of_eq h.symm)
  · exact (Finset.eq_of_subset_of_card_le (S_mono α k hle) (le_of_eq h)).symm

/-- The floor of `x + β` for `x ∈ [0,1)`, `β ∈ [0,1)` is `0` or `1`. -/
lemma floor_add_fract {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (y : ℝ) :
    ⌊x + Int.fract y⌋ = if 1 ≤ x + Int.fract y then 1 else 0 := by
  have h0 := Int.fract_nonneg y
  have h1 := Int.fract_lt_one y
  split_ifs with h
  · apply Int.floor_eq_iff.2; constructor <;> push_cast <;> linarith
  · apply Int.floor_eq_iff.2; constructor <;> push_cast <;> linarith

lemma floor_shift (m : ℤ) (x tα : ℝ) : ⌊(m : ℝ) + x + tα⌋ = m + ⌊x + tα⌋ := by
  rw [add_assoc, Int.floor_intCast_add]

/-- The length-`k` factor of the mechanical word at `i` is a function of `S (fract (iα+ρ))`. -/
noncomputable def Phi (α : ℝ) (k : ℕ) (s : Finset ℕ) : Fin k → ℤ := fun t =>
  ((if (t : ℕ) + 1 ∈ s then 1 else 0) - (if (t : ℕ) ∈ s then 1 else 0)) +
    (⌊(((t : ℕ) : ℝ) + 1) * α⌋ - ⌊((t : ℕ) : ℝ) * α⌋)

lemma mech_eq (α ρ : ℝ) (k i : ℕ) (t : Fin k) :
    mech α ρ (i + t) = Phi α k (S α k (Int.fract ((i : ℝ) * α + ρ))) t := by
  set x := Int.fract ((i : ℝ) * α + ρ) with hx
  have hx0 : 0 ≤ x := Int.fract_nonneg _
  have hx1 : x < 1 := Int.fract_lt_one _
  have hm : (i : ℝ) * α + ρ = (⌊(i : ℝ) * α + ρ⌋ : ℤ) + x := by
    rw [hx]; unfold Int.fract; ring
  have key : ∀ j : ℕ, ⌊((i + j : ℕ) : ℝ) * α + ρ⌋ = ⌊(i : ℝ) * α + ρ⌋ + ⌊(j : ℝ) * α⌋ +
      (if 1 ≤ x + Int.fract ((j : ℝ) * α) then 1 else 0) := by
    intro j
    have h1 : (j : ℝ) * α = (⌊(j : ℝ) * α⌋ : ℤ) + Int.fract ((j : ℝ) * α) := by
      unfold Int.fract; ring
    have : ((i + j : ℕ) : ℝ) * α + ρ =
        ((⌊(i : ℝ) * α + ρ⌋ + ⌊(j : ℝ) * α⌋ : ℤ) : ℝ) + (x + Int.fract ((j : ℝ) * α)) := by
      push_cast
      linear_combination hm + h1
    rw [this, Int.floor_intCast_add, floor_add_fract hx0 hx1]
  have hk := t.2
  have e1 := key ((t : ℕ) + 1)
  have e0 := key (t : ℕ)
  have hmem1 : ((t : ℕ) + 1) ∈ S α k x ↔ 1 ≤ x + Int.fract ((((t : ℕ) : ℝ) + 1) * α) := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    push_cast
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩
  have hmem0 : (t : ℕ) ∈ S α k x ↔ 1 ≤ x + Int.fract (((t : ℕ) : ℝ) * α) := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩
  unfold mech Phi
  have a1 : ((i + (t : ℕ) : ℕ) : ℝ) + 1 = ((i + ((t : ℕ) + 1) : ℕ) : ℝ) := by push_cast; ring
  rw [a1, e1, e0]
  push_cast
  simp only [hmem1, hmem0]
  ring

/-- A mechanical word has at most `k+1` distinct factors of length `k` (finite, and `ncard ≤ k+1`). -/
theorem mech_factors (α ρ : ℝ) (k : ℕ) :
    (Set.range (fun i : ℕ => (fun t : Fin k => mech α ρ (i + t)))).Finite ∧
    (Set.range (fun i : ℕ => (fun t : Fin k => mech α ρ (i + t)))).ncard ≤ k + 1 := by
  let T : Set (Finset ℕ) := Set.range (fun i : ℕ => S α k (Int.fract ((i : ℝ) * α + ρ)))
  have hsub : Set.range (fun i : ℕ => (fun t : Fin k => mech α ρ (i + t))) ⊆ (Phi α k) '' T := by
    rintro _ ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, by funext t; exact (mech_eq α ρ k i t).symm⟩
  have hT : T.ncard ≤ k + 1 := by
    have := Set.ncard_le_ncard_of_injOn (s := T) (t := ((Finset.range (k + 1) : Finset ℕ) : Set ℕ))
      Finset.card
      (by
        rintro _ ⟨i, rfl⟩
        simp only [Finset.coe_range, Set.mem_Iio]
        have := card_S_le α k (Int.fract_lt_one ((i : ℝ) * α + ρ))
        omega)
      (by
        rintro _ ⟨i, rfl⟩ _ ⟨i', rfl⟩ h
        exact S_eq_of_card_eq α k h)
      (Finset.finite_toSet _)
    simpa using this
  have hfin : T.Finite := by
    apply Set.Finite.subset (Finset.finite_toSet ((Finset.range (k + 1)).powerset))
    rintro _ ⟨i, rfl⟩
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
    exact Finset.filter_subset _ _
  refine ⟨(hfin.image _).subset hsub, ?_⟩
  calc _ ≤ ((Phi α k) '' T).ncard := Set.ncard_le_ncard hsub (hfin.image _)
    _ ≤ T.ncard := Set.ncard_image_le hfin
    _ ≤ k + 1 := hT

/-- A sequence that is, after a prefix of length `N`, a letter-to-letter coding of a mechanical word
has at most `N + k + 1` factors of length `k`. -/
theorem complexity_mech_tail {β : Type*} [Finite β] (w : ℕ → β) (α ρ : ℝ) (f : ℤ → β) (N : ℕ)
    (hw : ∀ n, w (N + n) = f (mech α ρ n)) (k : ℕ) : PiBlocks.complexity w k ≤ N + (k + 1) := by
  obtain ⟨hBfin0, hBn⟩ := mech_factors α ρ k
  let A : Set (Fin k → β) := (fun i : ℕ => (fun t : Fin k => w (i + t))) '' (Set.Iio N)
  let B : Set (Fin k → β) := (fun g : Fin k → ℤ => fun t => f (g t)) ''
    Set.range (fun i : ℕ => (fun t : Fin k => mech α ρ (i + t)))
  have hsub : Set.range (fun i : ℕ => (fun t : Fin k => w (i + t))) ⊆ A ∪ B := by
    rintro _ ⟨i, rfl⟩
    by_cases hi : i < N
    · exact Or.inl ⟨i, hi, rfl⟩
    · right
      obtain ⟨m, rfl⟩ : ∃ m, i = N + m := ⟨i - N, by omega⟩
      refine ⟨_, ⟨m, rfl⟩, ?_⟩
      funext t
      show f (mech α ρ (m + t)) = w (N + m + t)
      rw [show N + m + (t : ℕ) = N + (m + t) by ring, hw]
  have hAfin : A.Finite := (Set.finite_Iio N).image _
  have hBfin : B.Finite := hBfin0.image _
  have hIio : (Set.Iio N : Set ℕ).ncard = N := by
    rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  unfold PiBlocks.complexity
  rw [Nat.card_coe_set_eq]
  calc _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hsub (hAfin.union hBfin)
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ N + (k + 1) := by
      have h1 : A.ncard ≤ N := hIio ▸ Set.ncard_image_le (Set.finite_Iio N)
      have h2 : B.ncard ≤ k + 1 := (Set.ncard_image_le hBfin0).trans hBn
      omega

/-! ### From the Ridout library to base-`b` digits of π -/

/-- Base-`b` digit of π, position 1 = first digit after the point (the convention of
`SixSeven.Defs.digit`). -/
noncomputable def digit (b n : ℕ) : ℕ := (⌊(b : ℝ) ^ n * Real.pi⌋₊) % b

lemma digit_bridge (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    digit b (n + 1) = ((PiBlocks.digit Real.pi hb n : Fin b) : ℕ) := by
  have hbd := PiPower.fractionalDigit_bounds Real.pi hb n
  unfold PiPower.fractionalDigit at hbd
  have hnat : ((⌊(b : ℝ) ^ (n + 1) * Real.pi⌋₊ : ℕ) : ℤ) = ⌊(b : ℝ) ^ (n + 1) * Real.pi⌋ :=
    Int.natCast_floor_eq_floor (by positivity)
  have hdig : (((PiBlocks.digit Real.pi hb n : Fin b) : ℕ) : ℤ) =
      ⌊(b : ℝ) ^ (n + 1) * Real.pi⌋ - (b : ℤ) * ⌊(b : ℝ) ^ n * Real.pi⌋ := by
    change ((⌊Real.pi * (b : ℝ) ^ (n + 1)⌋ - (b : ℤ) * ⌊Real.pi * (b : ℝ) ^ n⌋).toNat : ℤ) = _
    rw [mul_comm Real.pi, mul_comm Real.pi]
    exact Int.toNat_of_nonneg hbd.1
  have hb0 : (b : ℤ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  apply Nat.cast_injective (R := ℤ)
  unfold digit
  rw [Int.natCast_mod, hnat, hdig]
  set q := ⌊(b : ℝ) ^ (n + 1) * Real.pi⌋
  set p := ⌊(b : ℝ) ^ n * Real.pi⌋
  have hq : q = (q - b * p) + b * p := by ring
  rw [hq, Int.add_mul_emod_self_left]
  simp only [add_sub_cancel_right]
  exact Int.emod_eq_of_lt hbd.1 hbd.2

/-- **No tail of the digits of π (in any base `b ≥ 2`) is a letter-to-letter coding of a
mechanical (rotation, e.g. Sturmian) word.**  Digits after the prefix are `f (mech α ρ n)`. -/
theorem not_mechanical_tail (b : ℕ) (hb : 2 ≤ b) (α ρ : ℝ) (f : ℤ → ℕ) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, digit b (N + n + 1) = f (mech α ρ n) := by
  rintro ⟨N, hN⟩
  let f' : ℤ → Fin b := fun m => ⟨f m % b, Nat.mod_lt _ (by omega)⟩
  have hw : ∀ n, PiBlocks.digit Real.pi hb (N + n) = f' (mech α ρ n) := by
    intro n
    apply Fin.ext
    have h1 := hN n
    rw [show N + n + 1 = (N + n) + 1 from rfl, digit_bridge b hb] at h1
    show ((PiBlocks.digit Real.pi hb (N + n) : Fin b) : ℕ) = f (mech α ρ n) % b
    rw [h1, Nat.mod_eq_of_lt (by rw [← h1]; exact (PiBlocks.digit Real.pi hb (N + n)).2)]
  obtain ⟨k, hk, hlt⟩ := PiBlocks.pi_complexity_two hb (1 / 2) (by norm_num) (2 * N + 2)
  have hle := complexity_mech_tail (PiBlocks.digit Real.pi hb) α ρ f' N hw k
  have hle' : ((PiBlocks.complexity (PiBlocks.digit Real.pi hb) k : ℕ) : ℝ) ≤ N + (k + 1) := by
    exact_mod_cast hle
  have hk' : (2 * N + 2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

/-- **Rung A7.** After a finite prefix, the digit of π is `6` where the mechanical word of slope
`α` and intercept `ρ` equals 1 (a Sturmian word when `α` is irrational and in `(0,1)`) and `7`
elsewhere.  False in every base `b ≥ 2` (digits `6`, `7` need `b ≥ 8`, but the argument does not). -/
def SturmianTail (b : ℕ) (α ρ : ℝ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, digit b (N + n + 1) = if mech α ρ n = 1 then 6 else 7

theorem not_sturmianTail (b : ℕ) (hb : 2 ≤ b) (α ρ : ℝ) : ¬ SturmianTail b α ρ :=
  not_mechanical_tail b hb α ρ (fun m => if m = 1 then 6 else 7)

#print axioms not_mechanical_tail
#print axioms not_sturmianTail

end A7
