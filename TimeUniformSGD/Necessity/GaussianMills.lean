import TimeUniformSGD.Necessity.NormalQuantile
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace TimeUniformSGD
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

theorem normal_pdf_formula (x : ℝ) :
    gaussianPDFReal 0 1 x = (1/Real.sqrt (2*Real.pi))*Real.exp (-x^2/2) := by
  simp [gaussianPDFReal]

theorem normal_pdf_hasDerivAt (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x*gaussianPDFReal 0 1 x) x := by
  have h := ((((hasDerivAt_id x).pow 2).neg.div_const 2).exp).const_mul (1/Real.sqrt (2*Real.pi))
  have heq : gaussianPDFReal 0 1 = fun y : ℝ => (1/Real.sqrt (2*Real.pi))*Real.exp (-y^2/2) :=
    funext normal_pdf_formula
  rw [heq]
  convert h using 1 <;> try rfl
  simp only [id_eq,Pi.pow_apply,Pi.neg_apply]
  ring

theorem normal_cdf_hasDerivAt (x : ℝ) : HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 x) x := by
  have hc : Continuous (gaussianPDFReal 0 1) := continuous_iff_continuousAt.mpr
    (fun y => (normal_pdf_hasDerivAt y).continuousAt)
  have he : (cdf (gaussianReal 0 1) : ℝ → ℝ) =
      fun y => (∫ t in (0:ℝ)..y, gaussianPDFReal 0 1 t) + cdf (gaussianReal 0 1) 0 := by
    ext y
    rw [normal_cdf_integral,normal_cdf_integral,
      ← intervalIntegral.integral_Iic_sub_Iic (integrable_gaussianPDFReal 0 1).integrableOn
        (integrable_gaussianPDFReal 0 1).integrableOn]
    ring
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const _

theorem mills_correction_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y => y/(1+y^2)*gaussianPDFReal 0 1 y)
      ((-1+2/(1+x^2)^2)*gaussianPDFReal 0 1 x) x := by
  have hd : 1+x^2 ≠ 0 := ne_of_gt (by positivity)
  have h := ((hasDerivAt_id x).div ((hasDerivAt_const x 1).add ((hasDerivAt_id x).pow 2)) hd).mul
    (normal_pdf_hasDerivAt x)
  convert h using 1 <;> try rfl
  simp only [id_eq,Pi.add_apply,Pi.div_apply,Pi.pow_apply]
  field_simp
  <;> ring

theorem mills_correction_tendsto_zero :
    Tendsto (fun x : ℝ => x/(1+x^2)*gaussianPDFReal 0 1 x) atTop (nhds 0) := by
  have hs : (0:ℝ) < Real.sqrt (2*Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have ht : Tendsto (fun x : ℝ => x⁻¹*(1/Real.sqrt (2*Real.pi))) atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_zero.mul_const (1/Real.sqrt (2*Real.pi))
  apply squeeze_zero' _ _ ht
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    exact mul_nonneg (div_nonneg (by linarith) (by positivity)) (gaussianPDFReal_nonneg _ _ _)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have hxp : 0 < x := by linarith
    have hr : x/(1+x^2) ≤ x⁻¹ := by
      rw [inv_eq_one_div]
      apply (div_le_div_iff₀ (by positivity) hxp).mpr
      nlinarith
    have hp : gaussianPDFReal 0 1 x ≤ 1/Real.sqrt (2*Real.pi) := by
      rw [normal_pdf_formula]
      have he : Real.exp (-x^2/2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
      simpa using mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1/Real.sqrt (2*Real.pi))
    exact mul_le_mul hr hp (gaussianPDFReal_nonneg _ _ _) (inv_nonneg.mpr hxp.le)

/-- Mills' lower bound, retaining the normalizing Gaussian density factor. -/
theorem normal_mills_lower (x : ℝ) :
    x/(1+x^2)*(1/Real.sqrt (2*Real.pi))*Real.exp (-x^2/2) ≤ 1-cdf (gaussianReal 0 1) x := by
  let F : ℝ → ℝ := fun y => cdf (gaussianReal 0 1) y + y/(1+y^2)*gaussianPDFReal 0 1 y
  have hder : ∀ y, HasDerivAt F ((2/(1+y^2)^2)*gaussianPDFReal 0 1 y) y := by
    intro y
    convert (normal_cdf_hasDerivAt y).add (mills_correction_hasDerivAt y) using 1 <;> try rfl
    ring
  have hmono : Monotone F := monotone_of_hasDerivAt_nonneg hder (fun y =>
    mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _))
  have ht : Tendsto F atTop (nhds 1) := by
    simpa only [add_zero] using (tendsto_cdf_atTop (gaussianReal 0 1)).add mills_correction_tendsto_zero
  have hh := hmono.ge_of_tendsto ht x
  dsimp only [F] at hh
  rw [normal_pdf_formula] at hh
  nlinarith only [hh]

end TimeUniformSGD
