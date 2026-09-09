import Mathlib.Probability.Martingale.Basic

namespace TimeUniformSGD

set_option autoImplicit false

universe uE uΩ

open MeasureTheory ProbabilityTheory

/-- Finite conditional expectations: integrability prevents the zero-default trap. -/
def ConditionalNoise {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Type uΩ} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : MeasurableSpace Ω) (σ : ℝ) (Z : Ω → E) : Prop :=
  Integrable Z μ ∧
  Integrable (fun ω => Real.exp (‖Z ω‖ ^ 2 / σ ^ 2)) μ ∧
  μ[Z | F] =ᵐ[μ] (fun _ => 0) ∧
  (∀ᵐ ω ∂μ, (μ[fun ω => Real.exp (‖Z ω‖ ^ 2 / σ ^ 2) | F]) ω ≤ Real.exp 1)

end TimeUniformSGD
