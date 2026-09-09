import TimeUniformSGD.Probability.ConditionalNoise
import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import Mathlib.Tactic.Linarith

namespace TimeUniformSGD

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The extended conditional bound forces finite unconditional exponential expectation. -/
theorem lintegral_finite_of_condLExp_bound {Ω : Type*} {mΩ F : MeasurableSpace Ω}
    {μ : Measure[mΩ] Ω} [IsProbabilityMeasure μ] (hF : F ≤ mΩ)
    (X : Ω → ℝ≥0∞) {c : ℝ≥0∞} (hc : c < ⊤)
    (hb : ∀ᵐ ω ∂μ, (μ⁻[X | F]) ω ≤ c) : (∫⁻ ω, X ω ∂μ) < ⊤ := by
  rw [← lintegral_condLExp hF μ X]
  apply lt_of_le_of_lt (lintegral_mono_ae hb)
  simpa using hc

/-- An exponential norm-square moment already supplies Bochner integrability of the noise. -/
theorem integrable_of_exp_norm_sq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {Z : Ω → E} {σ : ℝ}
    (hσ : 0 < σ) (hZ : AEStronglyMeasurable Z μ)
    (he : Integrable (fun ω => Real.exp (‖Z ω‖ ^ 2 / σ ^ 2)) μ) : Integrable Z μ := by
  apply (he.const_mul σ).mono' hZ
  filter_upwards [] with ω
  have h : ‖Z ω‖ / σ ≤ Real.exp ((‖Z ω‖ / σ) ^ 2) := by
    have hx := Real.add_one_le_exp ((‖Z ω‖ / σ) ^ 2)
    nlinarith [sq_nonneg (‖Z ω‖ / σ - 1 / 2)]
  rw [div_pow] at h
  exact (div_le_iff₀ hσ).mp h |>.trans_eq (mul_comm _ _)

end TimeUniformSGD
