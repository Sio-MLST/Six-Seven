import Mathlib

/-!
# The BBP formula

`π = ∑ₖ 16⁻ᵏ (4/(8k+1) − 2/(8k+4) − 1/(8k+5) − 1/(8k+6))`.
-/

open Real intervalIntegral MeasureTheory Set

namespace ERH.BBP

/-- The `k`-th term of the BBP series. -/
noncomputable def term (k : ℕ) : ℝ :=
  (1 / 16 : ℝ) ^ k * (4 / (8 * k + 1) - 2 / (8 * k + 4) - 1 / (8 * k + 5) - 1 / (8 * k + 6))

/-- The `k`-th summand as a function of `x`. -/
noncomputable def F (k : ℕ) (x : ℝ) : ℝ :=
  (1 / 16 : ℝ) ^ k * (4 * x ^ (8 * k) - 2 * x ^ (8 * k + 3) - x ^ (8 * k + 4) - x ^ (8 * k + 5))

lemma integral_F (k : ℕ) : ∫ x in (0 : ℝ)..1, F k x = term k := by
  have hI : ∀ n : ℕ, ∫ x in (0 : ℝ)..1, x ^ n = 1 / ((n : ℝ) + 1) := by
    intro n; simp [integral_pow]
  have hi : ∀ n : ℕ, IntervalIntegrable (fun x : ℝ => x ^ n) volume 0 1 := fun n =>
    (continuous_pow n).intervalIntegrable _ _
  have i0 := (hi (8 * k)).const_mul 4
  have i3 := (hi (8 * k + 3)).const_mul 2
  have i4 := hi (8 * k + 4)
  have i5 := hi (8 * k + 5)
  unfold F term
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((i0.sub i3).sub i4) i5,
    intervalIntegral.integral_sub (i0.sub i3) i4,
    intervalIntegral.integral_sub i0 i3,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hI, hI, hI, hI]
  push_cast
  ring

lemma hasSum_F {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun k => F k x) (16 * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8)) := by
  have hx8 : x ^ 8 / 16 < 1 := by
    have : x ^ 8 ≤ 1 := pow_le_one₀ hx.1 hx.2
    linarith
  have hg := (hasSum_geometric_of_lt_one (by positivity) hx8).mul_left
    (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5)
  have h16 : (16 - x ^ 8) ≠ 0 := by
    have : x ^ 8 ≤ 1 := pow_le_one₀ hx.1 hx.2
    linarith
  convert hg using 1
  · funext k
    unfold F
    have e : (x ^ 8 / 16) ^ k = x ^ (8 * k) / 16 ^ k := by rw [div_pow, ← pow_mul]
    rw [e, one_div, inv_pow]
    simp only [pow_add]
    field_simp
  · field_simp

lemma sum_integral :
    HasSum term (∫ x in (0 : ℝ)..1, 16 * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8)) := by
  have := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := 1) (F := F)
    (fun k : ℕ => fun _ : ℝ => (1 / 16 : ℝ) ^ k * 8)
    (f := fun x => 16 * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8))
    ?_ ?_ ?_ ?_ ?_
  · simpa [integral_F] using this
  · intro k
    exact (by unfold F; fun_prop : Continuous (F k)).aestronglyMeasurable
  · intro k
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le zero_le_one] at hx
    have h0 : 0 ≤ x := hx.1.le
    have h1 : x ≤ 1 := hx.2
    unfold F
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 16 : ℝ) ^ k)]
    gcongr
    have p : ∀ n : ℕ, 0 ≤ x ^ n ∧ x ^ n ≤ 1 := fun n => ⟨pow_nonneg h0 n, pow_le_one₀ h0 h1⟩
    have := p (8 * k); have := p (8 * k + 3); have := p (8 * k + 4); have := p (8 * k + 5)
    rw [abs_le]; constructor <;> linarith
  · exact Filter.Eventually.of_forall fun x hx => by
      have := (summable_geometric_of_lt_one (r := (1 / 16 : ℝ)) (by norm_num) (by norm_num)).mul_right 8
      exact this
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le zero_le_one] at hx
    exact hasSum_F ⟨hx.1.le, hx.2⟩

/-- The antiderivative. -/
noncomputable def A (y : ℝ) : ℝ :=
  2 * Real.log (2 - y ^ 2) - 2 * Real.log (y ^ 2 - 2 * y + 2) + 4 * Real.arctan (y - 1)

lemma den1 {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : 2 - y ^ 2 ≠ 0 := by
  nlinarith [hy.1, hy.2]

lemma den2 (y : ℝ) : y ^ 2 - 2 * y + 2 ≠ 0 := by nlinarith [sq_nonneg (y - 1)]

lemma deriv_alg (y p q : ℝ) (hp : p = y ^ 2 - 2) (hq : q = y ^ 2 - 2 * y + 2) (hp0 : p ≠ 0)
    (hq0 : q ≠ 0) :
    16 * (y - 1) / (p * q) = 2 * (-(2 * y) / -p) - 2 * ((2 * y - 2) / q) + 4 * (1 / q) := by
  field_simp
  subst hp hq
  ring

lemma hasDerivAt_A {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    HasDerivAt A (16 * (y - 1) / (y ^ 4 - 2 * y ^ 3 + 4 * y - 4)) y := by
  have h1 := den1 hy
  have h2 := den2 y
  have d1 : HasDerivAt (fun y : ℝ => 2 - y ^ 2) (-(2 * y)) y := by
    simpa using ((hasDerivAt_pow 2 y).const_sub 2)
  have d2 : HasDerivAt (fun y : ℝ => y ^ 2 - 2 * y + 2) (2 * y - 2) y := by
    have := (((hasDerivAt_pow 2 y).sub ((hasDerivAt_id y).const_mul 2)).add_const 2)
    simpa using this
  have d3 : HasDerivAt (fun y : ℝ => Real.arctan (y - 1)) (1 / (1 + (y - 1) ^ 2)) y := by
    simpa using ((hasDerivAt_id y).sub_const 1).arctan
  have key : HasDerivAt A (2 * (-(2 * y) / (2 - y ^ 2)) - 2 * ((2 * y - 2) / (y ^ 2 - 2 * y + 2))
      + 4 * (1 / (1 + (y - 1) ^ 2))) y :=
    ((d1.log h1).const_mul 2).sub ((d2.log h2).const_mul 2) |>.add (d3.const_mul 4)
  refine key.congr_deriv ?_
  have h3 : 1 + (y - 1) ^ 2 ≠ 0 := by positivity
  have h1' : y ^ 2 - 2 ≠ 0 := fun h => h1 (by linarith)
  rw [show y ^ 4 - 2 * y ^ 3 + 4 * y - 4 = (y ^ 2 - 2) * (y ^ 2 - 2 * y + 2) by ring,
    show 1 + (y - 1) ^ 2 = y ^ 2 - 2 * y + 2 by ring,
    show 2 - y ^ 2 = -(y ^ 2 - 2) by ring]
  exact (deriv_alg y (y ^ 2 - 2) (y ^ 2 - 2 * y + 2) rfl rfl h1' h2).symm

lemma integral_R : ∫ x in (0 : ℝ)..1, 16 * (x - 1) / (x ^ 4 - 2 * x ^ 3 + 4 * x - 4) = π := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := A)]
  · simp only [A]
    norm_num
    ring
  · intro y hy
    rw [uIcc_of_le zero_le_one] at hy
    exact hasDerivAt_A hy
  · apply ContinuousOn.intervalIntegrable
    intro y hy
    rw [uIcc_of_le zero_le_one] at hy
    have h4 : y ^ 4 - 2 * y ^ 3 + 4 * y - 4 ≠ 0 := by
      have : y ^ 4 - 2 * y ^ 3 + 4 * y - 4 = (y ^ 2 - 2) * (y ^ 2 - 2 * y + 2) := by ring
      rw [this]
      exact mul_ne_zero (fun h => (den1 hy) (by linarith)) (den2 y)
    exact ((by fun_prop : Continuous fun x : ℝ => 16 * (x - 1)).continuousAt.div
      (by fun_prop : Continuous fun x : ℝ => x ^ 4 - 2 * x ^ 3 + 4 * x - 4).continuousAt h4).continuousWithinAt

lemma integrand_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    16 * (4 - 2 * x ^ 3 - x ^ 4 - x ^ 5) / (16 - x ^ 8) =
      16 * (x - 1) / (x ^ 4 - 2 * x ^ 3 + 4 * x - 4) := by
  have h16 : 16 - x ^ 8 ≠ 0 := by
    have : x ^ 8 ≤ 1 := pow_le_one₀ hx.1 hx.2
    linarith
  have h4 : x ^ 4 - 2 * x ^ 3 + 4 * x - 4 ≠ 0 := by
    have : x ^ 4 - 2 * x ^ 3 + 4 * x - 4 = (x ^ 2 - 2) * (x ^ 2 - 2 * x + 2) := by ring
    rw [this]
    exact mul_ne_zero (fun h => (den1 hx) (by linarith)) (den2 x)
  rw [div_eq_div_iff h16 h4]
  ring

/-- **BBP formula.** -/
theorem hasSum_pi : HasSum term π := by
  have := sum_integral
  rwa [intervalIntegral.integral_congr (g := fun x => 16 * (x - 1) / (x ^ 4 - 2 * x ^ 3 + 4 * x - 4))
    (fun x hx => by
      rw [uIcc_of_le zero_le_one] at hx
      exact integrand_eq hx), integral_R] at this


/-- The bracket in the `k`-th BBP term. -/
noncomputable def c (k : ℕ) : ℝ :=
  4 / (8 * k + 1) - 2 / (8 * k + 4) - 1 / (8 * k + 5) - 1 / (8 * k + 6)

lemma term_eq (k : ℕ) : term k = (1 / 16 : ℝ) ^ k * c k := rfl

lemma c_pos (k : ℕ) : 0 < c k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold c
  have h1 : 2 / (8 * (k : ℝ) + 4) < 2 / (8 * k + 1) := by gcongr <;> linarith
  have h2 : 1 / (8 * (k : ℝ) + 5) ≤ 1 / (8 * k + 1) := by gcongr <;> linarith
  have h3 : 1 / (8 * (k : ℝ) + 6) ≤ 1 / (8 * k + 1) := by gcongr <;> linarith
  have h4 : 4 / (8 * (k : ℝ) + 1) = 2 / (8 * k + 1) + 1 / (8 * k + 1) + 1 / (8 * k + 1) := by
    ring
  linarith

lemma c_le (k : ℕ) : c k ≤ 4 / ((k : ℝ) + 1) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold c
  have h1 : 0 < 2 / (8 * (k : ℝ) + 4) := by positivity
  have h2 : 0 < 1 / (8 * (k : ℝ) + 5) := by positivity
  have h3 : 0 < 1 / (8 * (k : ℝ) + 6) := by positivity
  have h4 : 4 / (8 * (k : ℝ) + 1) ≤ 4 / ((k : ℝ) + 1) := by gcongr <;> linarith
  linarith

/-- The finite part of `16ⁿ π`: the BBP terms `k ≤ n`, scaled by `16ⁿ`. -/
noncomputable def S (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n + 1), (16 : ℝ) ^ (n - k) * c k

/-- The tail of `16ⁿ π`: the BBP terms `k > n`, scaled by `16ⁿ`. -/
noncomputable def T (n : ℕ) : ℝ := ∑' j : ℕ, (16 : ℝ) ^ n * term (j + (n + 1))

lemma summable_scaled (n : ℕ) : Summable fun k => (16 : ℝ) ^ n * term k :=
  (hasSum_pi.mul_left ((16 : ℝ) ^ n)).summable

/-- `16ⁿ π = S n + T n`. -/
theorem pi_split (n : ℕ) : (16 : ℝ) ^ n * π = S n + T n := by
  have h := (hasSum_pi.mul_left ((16 : ℝ) ^ n)).tsum_eq
  rw [← h, ← Summable.sum_add_tsum_nat_add (n + 1) (summable_scaled n)]
  congr 1
  unfold S
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [term_eq]
  have : (16 : ℝ) ^ n = 16 ^ (n - k) * 16 ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [this]
  have h16 : (16 : ℝ) ^ k * (1 / 16) ^ k = 1 := by rw [← mul_pow]; norm_num
  calc (16 : ℝ) ^ (n - k) * 16 ^ k * ((1 / 16) ^ k * c k)
      = 16 ^ (n - k) * (16 ^ k * (1 / 16) ^ k) * c k := by ring
    _ = 16 ^ (n - k) * c k := by rw [h16]; ring

lemma term_pos (k : ℕ) : 0 < term k := by
  rw [term_eq]; exact mul_pos (by positivity) (c_pos k)

lemma T_pos (n : ℕ) : 0 < T n := by
  have hs : Summable fun j : ℕ => (16 : ℝ) ^ n * term (j + (n + 1)) :=
    (summable_nat_add_iff (n + 1)).mpr (summable_scaled n)
  exact hs.tsum_pos (fun j => (mul_pos (by positivity) (term_pos _)).le) 0
    (mul_pos (by positivity) (term_pos _))

lemma scaled_term_le (n j : ℕ) :
    (16 : ℝ) ^ n * term (j + (n + 1)) ≤ (1 / 16 : ℝ) ^ (j + 1) * (4 / ((n : ℝ) + 1)) := by
  rw [term_eq]
  have hc : c (j + (n + 1)) ≤ 4 / ((n : ℝ) + 1) := by
    refine (c_le _).trans ?_
    have : (n : ℝ) + 1 ≤ ((j + (n + 1) : ℕ) : ℝ) + 1 := by
      push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) this
  have e : (16 : ℝ) ^ n * (1 / 16) ^ (j + (n + 1)) = (1 / 16) ^ (j + 1) := by
    have h : (16 : ℝ) ^ n * (1 / 16) ^ n = 1 := by rw [← mul_pow]; norm_num
    calc (16 : ℝ) ^ n * (1 / 16) ^ (j + (n + 1)) = (16 ^ n * (1 / 16) ^ n) * (1 / 16) ^ (j + 1) := by
          rw [show j + (n + 1) = n + (j + 1) by omega, pow_add]; ring
      _ = (1 / 16) ^ (j + 1) := by rw [h, one_mul]
  rw [← mul_assoc, e]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

lemma T_le (n : ℕ) : T n ≤ 1 / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hs : Summable fun j : ℕ => (16 : ℝ) ^ n * term (j + (n + 1)) :=
    (summable_nat_add_iff (n + 1)).mpr (summable_scaled n)
  have h2 : HasSum (fun j : ℕ => (1 / 16 : ℝ) ^ (j + 1) * (4 / ((n : ℝ) + 1)))
      ((1 / 16 * (1 - 1 / 16)⁻¹) * (4 / ((n : ℝ) + 1))) := by
    have := ((hasSum_geometric_of_lt_one (r := (1 / 16 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (1 / 16 : ℝ)).mul_right (4 / ((n : ℝ) + 1))
    have e : (fun j : ℕ => (1 / 16 : ℝ) ^ (j + 1) * (4 / ((n : ℝ) + 1))) =
        fun i : ℕ => 1 / 16 * (1 / 16 : ℝ) ^ i * (4 / ((n : ℝ) + 1)) := by
      funext j; ring
    rw [e]; exact this
  have h3 : T n ≤ (1 / 16 * (1 - 1 / 16)⁻¹) * (4 / ((n : ℝ) + 1)) :=
    hs.tsum_le_tsum (scaled_term_le n) h2.summable |>.trans_eq h2.tsum_eq
  have h4 : (1 / 16 * (1 - 1 / 16 : ℝ)⁻¹) * (4 / ((n : ℝ) + 1)) = (4 / 15) * (1 / ((n : ℝ) + 1)) := by
    field_simp; norm_num
  rw [h4] at h3
  have : 0 < 1 / ((n : ℝ) + 1) := by positivity
  nlinarith

/-- The first hex digit of a non-negative real, one shift in: `⌊16x⌋ mod 16 = ⌊16 {x}⌋`. -/
lemma floor_mul_sixteen_mod {x : ℝ} (hx : 0 ≤ x) :
    ⌊16 * x⌋₊ % 16 = ⌊16 * Int.fract x⌋₊ := by
  have hf0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hf1 : Int.fract x < 1 := Int.fract_lt_one x
  have hfl : (⌊x⌋ : ℝ) = (⌊x⌋₊ : ℝ) := by
    rw [← Int.natCast_floor_eq_floor hx]; simp
  have hx' : 16 * x = 16 * Int.fract x + ((16 * ⌊x⌋₊ : ℕ) : ℝ) := by
    have := Int.floor_add_fract x
    push_cast
    rw [← hfl]
    linarith
  rw [hx', Nat.floor_add_natCast (by positivity)]
  have hlt : ⌊16 * Int.fract x⌋₊ < 16 := by
    rw [Nat.floor_lt (by positivity)]; push_cast; linarith
  omega

/-- **Hex digit via BBP.** The `(n+1)`-st hexadecimal digit of π is `⌊16 {S n + T n}⌋`. -/
theorem hexDigit_eq (n : ℕ) :
    ⌊(16 : ℝ) ^ (n + 1) * π⌋₊ % 16 = ⌊16 * Int.fract (S n + T n)⌋₊ := by
  have h : (16 : ℝ) ^ (n + 1) * π = 16 * ((16 : ℝ) ^ n * π) := by ring
  rw [h, floor_mul_sixteen_mod (by positivity), pi_split]

end ERH.BBP

#print axioms ERH.BBP.hasSum_pi
#print axioms ERH.BBP.pi_split
#print axioms ERH.BBP.T_pos
#print axioms ERH.BBP.T_le
#print axioms ERH.BBP.hexDigit_eq
