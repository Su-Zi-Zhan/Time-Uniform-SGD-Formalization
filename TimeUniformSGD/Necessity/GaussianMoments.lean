import TimeUniformSGD.Necessity.Context
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace TimeUniformSGD
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem gaussian_exp_sq_density (v : ℝ≥0) (c x : ℝ) :
    gaussianPDFReal 0 v x * Real.exp (c * x^2) =
      (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(1 / (2 * v) - c) * x^2) := by
  simp only [gaussianPDFReal, sub_zero, one_div]
  rw [mul_assoc, ← Real.exp_add]
  congr 1
  congr 1
  ring

theorem gaussian_exp_sq_integrable {v : ℝ≥0} (hv : 0 < v) {c : ℝ}
    (hc : c < 1 / (2 * (v : ℝ))) :
    Integrable (fun x : ℝ => Real.exp (c * x^2)) (gaussianReal 0 v) := by
  rw [gaussianReal_of_var_ne_zero 0 hv.ne',
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF, smul_eq_mul, gaussian_exp_sq_density]
  exact (integrable_exp_neg_mul_sq (sub_pos.mpr hc)).const_mul _

theorem gaussian_exp_sq_integral {v : ℝ≥0} (hv : 0 < v) {c : ℝ}
    (hc : c < 1 / (2 * (v : ℝ))) :
    (∫ x : ℝ, Real.exp (c * x^2) ∂gaussianReal 0 v) =
      (Real.sqrt (1 - 2 * (v : ℝ) * c))⁻¹ := by
  have hvR : 0 < (v : ℝ) := hv
  have hk : 0 < 1 / (2 * (v : ℝ)) - c := sub_pos.mpr hc
  have hd : 0 < 1 - 2 * (v : ℝ) * c := by
    have := (lt_div_iff₀ (show 0 < 2 * (v : ℝ) by positivity)).mp hc
    nlinarith
  rw [integral_gaussianReal_eq_integral_smul hv.ne']
  simp only [smul_eq_mul, gaussian_exp_sq_density]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_inv]
  congr 1
  field_simp
  <;> ring

theorem gaussianVarianceFactor_bounds : 0 < gaussianVarianceFactor ∧ gaussianVarianceFactor < 1/2 := by
  have he := Real.exp_pos (-2)
  have he1 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  unfold gaussianVarianceFactor
  constructor <;> linarith

theorem gaussianVarianceFactor_quarter : 1/4 ≤ gaussianVarianceFactor := by
  have he : 2 ≤ Real.exp (2 : ℝ) := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hi : Real.exp (-2) ≤ 1/2 := by
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num at he ⊢; exact he)
  unfold gaussianVarianceFactor
  linarith

/-- Exact moment formula plus integrability certify the two Gaussian variance calibrations. -/
theorem gaussian_noise_moments {σ : ℝ} (hσ : 0 < σ) {v : ℝ≥0} (hv : 0 < v)
    (hvar : (v : ℝ) ≤ gaussianVarianceFactor * σ^2) :
    Integrable (fun x : ℝ => Real.exp (|x|^2 / σ^2)) (gaussianReal 0 v) ∧
      (∫ x : ℝ, Real.exp (|x|^2 / σ^2) ∂gaussianReal 0 v) ≤ Real.exp 1 := by
  have hs : 0 < σ^2 := sq_pos_of_pos hσ
  have hvR : 0 < (v : ℝ) := hv
  have hb : 2 * (v : ℝ) < σ^2 := by
    have := mul_lt_mul_of_pos_right gaussianVarianceFactor_bounds.2 hs
    nlinarith
  have hc : 1 / σ^2 < 1 / (2 * (v : ℝ)) :=
    one_div_lt_one_div_of_lt (by positivity) hb
  have hid : (fun x : ℝ => Real.exp (|x|^2 / σ^2)) =
      (fun x : ℝ => Real.exp ((1 / σ^2) * x^2)) := by
    ext x
    rw [sq_abs]
    congr 1
    ring
  rw [hid]
  refine ⟨gaussian_exp_sq_integrable hv hc, ?_⟩
  rw [gaussian_exp_sq_integral hv hc]
  have hd : Real.exp (-2) ≤ 1 - 2 * (v : ℝ) * (1 / σ^2) := by
    have hh : 2 * (v : ℝ) / σ^2 ≤ 1 - Real.exp (-2) := by
      apply (div_le_iff₀ hs).mpr
      unfold gaussianVarianceFactor at hvar
      nlinarith only [hvar]
    simp only [div_eq_mul_inv, one_mul] at hh ⊢
    linarith only [hh]
  have hroot : Real.exp (-1) ≤ Real.sqrt (1 - 2 * (v : ℝ) * (1 / σ^2)) := by
    have := Real.sqrt_le_sqrt hd
    have he : Real.exp (-1) ^ 2 = Real.exp (-2) := by rw [sq, ← Real.exp_add]; norm_num
    rwa [← he, Real.sqrt_sq (Real.exp_pos (-1)).le] at this
  have hi := one_div_le_one_div_of_le (Real.exp_pos (-1)) hroot
  simpa only [one_div, ← Real.exp_neg, neg_neg] using hi

end TimeUniformSGD
