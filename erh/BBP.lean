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

end ERH.BBP

#print axioms ERH.BBP.hasSum_pi
