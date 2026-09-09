import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-! Pointwise estimates for the conditional directional MGF.
The remainder estimate uses coefficient one, then recovers the paper's exact exponent 2s. -/
namespace TimeUniformSGD

set_option autoImplicit false

/-- Convex interpolation between `exp 0` and `exp q`. -/
theorem exp_fraction_le (θ q : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Real.exp (θ * q) ≤ (1 - θ) + θ * Real.exp q := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ q)
    (sub_nonneg.mpr hθ1) hθ0 (by ring : (1 - θ) + θ = 1)
  simpa only [smul_eq_mul, Real.exp_zero, mul_zero, zero_add, mul_one] using h

theorem exp_remainder_le (x : ℝ) :
    Real.exp x ≤ 1 + x + x ^ 2 * Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, zero_add] at h
  have hc : Complex.exp (x : ℂ) - (1 + (x : ℂ)) = ((Real.exp x - (1 + x) : ℝ) : ℂ) := by
    simp
  rw [hc, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
  have := le_abs_self (Real.exp x - (1 + x))
  linarith

theorem two_mul_mul_exp_le (s : ℝ) (hs : 0 ≤ s) :
    2 * s * Real.exp s ≤ Real.exp (2 * s) - 1 := by
  have h := (Real.self_le_sinh_iff).mpr hs
  rw [Real.sinh_eq] at h
  have hm := mul_le_mul_of_nonneg_right h (Real.exp_nonneg s)
  have h1 : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp s * Real.exp s = Real.exp (2 * s) := by rw [← Real.exp_add]; congr 1; ring
  nlinarith

theorem mul_exp_half_le (q : ℝ) (hq : 0 ≤ q) :
    q * Real.exp (q / 2) ≤ Real.exp q - 1 := by
  have h := two_mul_mul_exp_le (q / 2) (by positivity)
  simpa only [show 2 * (q / 2) = q by ring] using h

theorem mgf_coefficient_bound (s : ℝ) (hs : 0 ≤ s) :
    1 + (Real.exp 1 - 1) * s * Real.exp (s / 2) ≤ Real.exp (2 * s) := by
  have he : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_three]
  have hc := mul_le_mul_of_nonneg_right he (show 0 ≤ s * Real.exp (s / 2) by positivity)
  have hm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show s / 2 ≤ s by linarith))
    (show 0 ≤ 2 * s by positivity)
  have hb := two_mul_mul_exp_le s hs
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem directional_exp_remainder (σ : ℝ) (hσ : 0 < σ) (u z : E) :
    Real.exp (inner ℝ u z) ≤ 1 + inner ℝ u z +
      (σ ^ 2 * ‖u‖ ^ 2) * Real.exp (σ ^ 2 * ‖u‖ ^ 2 / 2) *
        (Real.exp (‖z‖ ^ 2 / σ ^ 2) - 1) := by
  let s := σ ^ 2 * ‖u‖ ^ 2
  let q := ‖z‖ ^ 2 / σ ^ 2
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hsq : s * q = ‖u‖ ^ 2 * ‖z‖ ^ 2 := by dsimp [s, q]; field_simp
  have hc := abs_real_inner_le_norm u z
  have hnorm : 0 ≤ ‖u‖ * ‖z‖ := by positivity
  have hx2 : (inner ℝ u z) ^ 2 ≤ s * q := by
    have h := (sq_le_sq₀ (abs_nonneg _) hnorm).mpr hc
    simpa [sq_abs, mul_pow, hsq] using h
  have hsum : |inner ℝ u z| ≤ (s + q) / 2 := by
    have ht : 0 ≤ (σ * ‖u‖ - ‖z‖ / σ) ^ 2 := sq_nonneg _
    have hq' : (‖z‖ / σ) ^ 2 = q := by dsimp [q]; rw [div_pow]
    have hp : (σ * ‖u‖) * (‖z‖ / σ) = ‖u‖ * ‖z‖ := by field_simp
    nlinarith
  have hxexp := mul_le_mul hx2 (Real.exp_le_exp.mpr hsum) (Real.exp_nonneg _)
    (mul_nonneg hs hq)
  have he : (s * q) * Real.exp ((s + q) / 2) =
      (s * Real.exp (s / 2)) * (q * Real.exp (q / 2)) := by
    rw [show (s + q) / 2 = s / 2 + q / 2 by ring, Real.exp_add]; ring
  rw [he] at hxexp
  have hh := mul_le_mul_of_nonneg_left (mul_exp_half_le q hq)
    (show 0 ≤ s * Real.exp (s / 2) by positivity)
  have hr := exp_remainder_le (inner ℝ u z)
  change Real.exp (inner ℝ u z) ≤ 1 + inner ℝ u z + s * Real.exp (s / 2) * (Real.exp q - 1)
  linarith

theorem compensated_exp_domination (σ : ℝ) (hσ : 0 < σ) (u z : E) :
    Real.exp (inner ℝ u z - 2 * σ ^ 2 * ‖u‖ ^ 2) ≤ Real.exp (‖z‖ ^ 2 / σ ^ 2) := by
  apply Real.exp_le_exp.mpr
  have hc := real_inner_le_norm u z
  have hs := sq_nonneg (σ * ‖u‖ - ‖z‖ / σ)
  have hp : (σ * ‖u‖) * (‖z‖ / σ) = ‖u‖ * ‖z‖ := by field_simp
  have hq : (‖z‖ / σ) ^ 2 = ‖z‖ ^ 2 / σ ^ 2 := div_pow _ _ _
  have hz : 0 ≤ ‖z‖ ^ 2 / σ ^ 2 := by positivity
  nlinarith [sq_nonneg (σ * ‖u‖)]

theorem damped_coefficient_bounds (s : ℝ) (hs : 0 ≤ s) :
    0 ≤ s * Real.exp (-(3 * s / 2)) ∧ s * Real.exp (-(3 * s / 2)) ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  have he : s ≤ Real.exp (3 * s / 2) := by
    have := Real.add_one_le_exp (3 * s / 2)
    linarith
  have h := mul_le_mul_of_nonneg_right he (Real.exp_nonneg (-(3 * s / 2)))
  simpa only [← Real.exp_add, add_neg_cancel, Real.exp_zero] using h

theorem damped_direction_bound (σ : ℝ) (hσ : 0 < σ) (u : E) :
    ‖Real.exp (-(2 * σ ^ 2 * ‖u‖ ^ 2)) • u‖ ≤ 1 / σ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), le_div_iff₀ hσ]
  have he : σ * ‖u‖ ≤ Real.exp (2 * σ ^ 2 * ‖u‖ ^ 2) := by
    have hh := Real.add_one_le_exp (2 * σ ^ 2 * ‖u‖ ^ 2)
    nlinarith [sq_nonneg (σ * ‖u‖ - 1 / 2)]
  have h := mul_le_mul_of_nonneg_right he (Real.exp_nonneg (-(2 * σ ^ 2 * ‖u‖ ^ 2)))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  nlinarith

theorem compensated_exp_remainder (σ : ℝ) (hσ : 0 < σ) (u z : E) :
    let s := σ ^ 2 * ‖u‖ ^ 2
    Real.exp (inner ℝ u z - 2 * s) ≤ Real.exp (-(2 * s)) +
      inner ℝ (Real.exp (-(2 * s)) • u) z +
        (s * Real.exp (-(3 * s / 2))) * (Real.exp (‖z‖ ^ 2 / σ ^ 2) - 1) := by
  dsimp only
  let s := σ ^ 2 * ‖u‖ ^ 2
  have h := mul_le_mul_of_nonneg_right (directional_exp_remainder σ hσ u z)
    (Real.exp_nonneg (-(2 * s)))
  have he : Real.exp (s / 2) * Real.exp (-(2 * s)) = Real.exp (-(3 * s / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [show inner ℝ u z - 2 * (σ ^ 2 * ‖u‖ ^ 2) = inner ℝ u z + -(2 * s) by rfl,
    Real.exp_add, inner_smul_left]
  simp only [conj_trivial]
  dsimp only [s] at he h ⊢
  rw [← he]
  nlinarith only [h]

theorem compensated_coefficient_bound (s : ℝ) (hs : 0 ≤ s) :
    Real.exp (-(2 * s)) + (s * Real.exp (-(3 * s / 2))) * (Real.exp 1 - 1) ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right (mgf_coefficient_bound s hs) (Real.exp_nonneg (-(2 * s)))
  have he : Real.exp (s / 2) * Real.exp (-(2 * s)) = Real.exp (-(3 * s / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  rw [← he]
  nlinarith only [h]

end TimeUniformSGD
