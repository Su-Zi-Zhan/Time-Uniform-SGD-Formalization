import TimeUniformSGD.Probability.Coverage
import TimeUniformSGD.Necessity.SublevelGeometry
import Mathlib.Probability.Distributions.Gaussian.Real

namespace TimeUniformSGD

set_option autoImplicit false

universe uE uΩ uSeed

open MeasureTheory ProbabilityTheory

/-- Full hypotheses fixed throughout the necessity proof; η may depend on α. -/
def NecessityHypotheses (h : RateProfile) (L R σ α : ℝ) (η : Schedule)
    (b : Boundary) (B : ℝ) (n₀ : ℕ+) : Prop :=
  0 < L ∧ 0 < R ∧ 0 < σ ∧ 0 < α ∧ α < 1 ∧ AdmissibleProfile h ∧
  NonnegativeSchedule η ∧ ValidBoundary.{uE, uΩ, uSeed} L R σ η α b ∧
  0 < B ∧ ∀ n : ℕ+, n₀ ≤ n → b n ≤ B * rateEnvelope h n

/-- Generalized inverse of the standard normal CDF, evaluated at 1-α/2.
For 0<α<1 the inverse is unique; that fact remains a proof obligation. -/
noncomputable def normalQuantile (α : ℝ) : ℝ :=
  sInf {z : ℝ | 1 - α / 2 ≤ (gaussianReal 0 1).real (Set.Iic z)}

noncomputable def epochEnvelope (h : RateProfile) (j : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ n : ℕ+, dyadicTime j ≤ (n : ℕ) ∧
    (n : ℕ) ≤ dyadicTime (j + 1) ∧
    v = h n * Real.sqrt ((dyadicTime j : ℝ) / (n : ℝ))}

noncomputable def gaussianVarianceFactor : ℝ := (1 - Real.exp (-2)) / 2

noncomputable def ceilingConstant : ℝ :=
  800 / (gaussianVarianceFactor * (Real.log 2 / 4))

end TimeUniformSGD
