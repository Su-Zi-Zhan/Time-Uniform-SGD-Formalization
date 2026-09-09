import TimeUniformSGD.Necessity.GaussianSequence
import TimeUniformSGD.Probability.ConditionalNoise
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace TimeUniformSGD
set_option autoImplicit false
universe uE uΩ uSeed
open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem gaussianInnovation_integrable (v : ℝ≥0) (t : ℕ) :
    Integrable (gaussianInnovation.{uΩ} t) (gaussianSequenceMeasure v) := by
  have hi : Integrable id (gaussianReal 0 v) := memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  rw [← (gaussianInnovation_law.{uΩ} v t).map_eq] at hi
  exact hi.comp_measurable (gaussianInnovation_measurable t)

theorem gaussianInnovation_mean (v : ℝ≥0) (t : ℕ) :
    (∫ ω, gaussianInnovation.{uΩ} t ω ∂gaussianSequenceMeasure v) = 0 := by
  rw [(gaussianInnovation_law v t).integral_eq, integral_id_gaussianReal]

theorem gaussianInnovation_exp_moments {σ : ℝ} (hσ : 0 < σ) {v : ℝ≥0} (hv : 0 < v)
    (hvar : (v : ℝ) ≤ gaussianVarianceFactor * σ^2) (t : ℕ) :
    Integrable (fun ω => Real.exp (|gaussianInnovation.{uΩ} t ω|^2 / σ^2)) (gaussianSequenceMeasure v) ∧
      (∫ ω, Real.exp (|gaussianInnovation.{uΩ} t ω|^2 / σ^2) ∂gaussianSequenceMeasure v) ≤ Real.exp 1 := by
  obtain ⟨hi, hb⟩ := gaussian_noise_moments hσ hv hvar
  constructor
  · rw [← (gaussianInnovation_law.{uΩ} v t).map_eq] at hi
    exact hi.comp_measurable (gaussianInnovation_measurable t)
  · have he := (gaussianInnovation_law.{uΩ} v t).integral_comp hi.aestronglyMeasurable
    exact he.trans_le hb

theorem gaussianInnovation_conditionalNoise {σ : ℝ} (hσ : 0 < σ) {v : ℝ≥0} (hv : 0 < v)
    (hvar : (v : ℝ) ≤ gaussianVarianceFactor * σ^2) (t : ℕ) :
    ConditionalNoise (gaussianSequenceMeasure.{uΩ} v)
      (preQueryFiltration gaussianSeed.{uΩ,uSeed} gaussianSeed_measurable t) σ
      (fun ω => (ULift.up (gaussianInnovation t ω) : ULift.{uE} ℝ)) := by
  let ξ := gaussianSeed.{uΩ,uSeed}
  let F := preQueryFiltration ξ gaussianSeed_measurable
  let Z : GaussianSample.{uΩ} → ULift.{uE} ℝ := fun ω => ULift.up (gaussianInnovation t ω)
  let m₁ := MeasurableSpace.comap (ξ t) inferInstance
  letI : MeasurableSpace GaussianSample.{uΩ} := MeasurableSpace.pi
  have hZ : StronglyMeasurable[m₁] Z := by
    letI : MeasurableSpace GaussianSample.{uΩ} := m₁
    exact (measurable_up.comp (measurable_down.comp (comap_measurable (ξ t)))).stronglyMeasurable
  have hind := seed_indep_preQuery ξ gaussianSeed_measurable (gaussianSequenceMeasure v)
    (gaussianSeed_independent v) t
  have hZint : Integrable Z (gaussianSequenceMeasure v) :=
    (LinearIsometryEquiv.ulift ℝ ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
      (gaussianInnovation_integrable v t)
  have hmean : (∫ ω, Z ω ∂gaussianSequenceMeasure v) = 0 := by
    have he := (LinearIsometryEquiv.ulift ℝ ℝ).symm.toLinearIsometry.integral_comp_comm
      (μ := gaussianSequenceMeasure.{uΩ} v) (gaussianInnovation t)
    change (∫ ω, Z ω ∂gaussianSequenceMeasure v) = ULift.up (∫ ω, gaussianInnovation t ω ∂gaussianSequenceMeasure v) at he
    rw [he, gaussianInnovation_mean]
    rfl
  have hc := condExp_indep_eq (gaussianSeed_measurable t).comap_le (F.le t) hZ hind
  have hsm : StronglyMeasurable[m₁] (fun ω => Real.exp (‖Z ω‖^2 / σ^2)) :=
    Real.continuous_exp.comp_stronglyMeasurable ((hZ.norm.pow 2).div stronglyMeasurable_const)
  have hcExp := condExp_indep_eq (gaussianSeed_measurable t).comap_le (F.le t) hsm hind
  obtain ⟨hiExp, hbExp⟩ := gaussianInnovation_exp_moments.{uΩ} hσ hv hvar t
  refine ⟨hZint, hiExp, ?_, ?_⟩
  · simpa only [hmean] using hc
  · filter_upwards [hcExp] with ω hω
    rw [hω]
    exact hbExp

end TimeUniformSGD
