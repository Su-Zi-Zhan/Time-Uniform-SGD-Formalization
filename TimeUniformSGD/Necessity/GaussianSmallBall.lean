import TimeUniformSGD.Necessity.GaussianSequence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace TimeUniformSGD
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem gaussianPDFReal_ceiling (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal 0 v x ≤ (Real.sqrt (2*Real.pi*v))⁻¹ := by
  unfold gaussianPDFReal
  have he : Real.exp (-(x-0)^2/(2*(v:ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ (Real.sqrt (2*Real.pi*v))⁻¹ by positivity)
  simpa only [one_div, mul_one] using hh

theorem gaussian_interval_measure_le {v : ℝ≥0} (hv : 0 < v) {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 v) (Set.Icc a b) ≤ ENNReal.ofReal ((b-a) / Real.sqrt (2*Real.pi*v)) := by
  rw [gaussianReal_apply_eq_integral 0 hv.ne']
  apply ENNReal.ofReal_le_ofReal
  have hh := setIntegral_mono_on (integrable_gaussianPDFReal 0 v).integrableOn
    (continuous_const.integrableOn_Icc : IntegrableOn (fun _ : ℝ => (Real.sqrt (2*Real.pi*v))⁻¹)
      (Set.Icc a b)) measurableSet_Icc (fun x _ => gaussianPDFReal_ceiling v x)
  simpa [Real.volume_real_Icc, hab, max_eq_left (sub_nonneg.mpr hab), div_eq_mul_inv] using hh

theorem gaussian_translated_smallBall {v : ℝ≥0} (hv : 0 < v) {η r : ℝ}
    (hη : 0 < η) (hr : 0 ≤ r) (a : ℝ) :
    (gaussianReal 0 v) {z | |a-η*z| ≤ r} ≤ ENNReal.ofReal (2*r/(η*Real.sqrt (2*Real.pi*v))) := by
  have he : {z : ℝ | |a-η*z| ≤ r} = Set.Icc ((a-r)/η) ((a+r)/η) := by
    ext z
    simp only [Set.mem_setOf_eq, abs_le, Set.mem_Icc, div_le_iff₀ hη, le_div_iff₀ hη]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> nlinarith
  rw [he]
  have hh := gaussian_interval_measure_le hv (show (a-r)/η ≤ (a+r)/η by
    apply div_le_div_of_nonneg_right _ hη.le; linarith)
  convert hh using 1
  congr 1
  ring

/-- Independence integrates the same translated density bound for an arbitrary random center. -/
theorem independent_gaussian_smallBall {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A Z : Ω → ℝ) (hA : Measurable A) (hZ : Measurable Z)
    (hi : IndepFun A Z μ) {v : ℝ≥0} (hv : 0 < v) (hlaw : HasLaw Z (gaussianReal 0 v) μ)
    {η r : ℝ} (hη : 0 < η) (hr : 0 ≤ r) :
    μ {ω | |A ω-η*Z ω| ≤ r} ≤ ENNReal.ofReal (2*r/(η*Real.sqrt (2*Real.pi*v))) := by
  let S : Set (ℝ × ℝ) := {p | |p.1-η*p.2| ≤ r}
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have he := hi.map_prod_eq_prod_map_map hA.aemeasurable hZ.aemeasurable
  rw [hlaw.map_eq] at he
  have hmeasure : μ {ω | |A ω-η*Z ω| ≤ r} = ((μ.map A).prod (gaussianReal 0 v)) S := by
    rw [← he, Measure.map_apply (hA.prodMk hZ) hS]
    rfl
  rw [hmeasure, Measure.prod_apply hS]
  haveI : IsProbabilityMeasure (μ.map A) := Measure.isProbabilityMeasure_map hA.aemeasurable
  calc
    _ ≤ ∫⁻ a : ℝ, ENNReal.ofReal (2*r/(η*Real.sqrt (2*Real.pi*v))) ∂μ.map A :=
      lintegral_mono fun a => gaussian_translated_smallBall hv hη hr a
    _ = _ := by simp

end TimeUniformSGD
