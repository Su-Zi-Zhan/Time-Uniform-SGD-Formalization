import TimeUniformSGD.Optimization.Objective
import TimeUniformSGD.Basic.Profiles
import TimeUniformSGD.Probability.ConditionalNoise
import Mathlib.Probability.Independence.Basic

namespace TimeUniformSGD

set_option autoImplicit false

universe uE uΩ uSeed

open MeasureTheory ProbabilityTheory

/-- Repeated instance data, with independent seeds but possibly dependent noise.
The space universes are parameters; no small/standard-Borel sample-space field occurs. -/
structure ProblemInstance (L R σ : ℝ) where
  E : Type uE
  [normed : NormedAddCommGroup E]
  [innerProduct : InnerProductSpace ℝ E]
  [complete : CompleteSpace E]
  [measurableE : MeasurableSpace E]
  [borelE : BorelSpace E]
  ambient : AmbientAllowed E
  objective : SmoothConvexObjective E L
  x0 : E
  xstar : E
  minimizes : ∀ x, objective.f xstar ≤ objective.f x
  initial_distance : ‖x0 - xstar‖ ≤ R
  Ω : Type uΩ
  [measurableΩ : MeasurableSpace Ω]
  μ : Measure Ω
  [probability : IsProbabilityMeasure μ]
  Seed : Type uSeed
  [measurableSeed : MeasurableSpace Seed]
  ξ : ℕ → Ω → Seed
  seed_measurable : ∀ t, Measurable (ξ t)
  seed_independent : iIndepFun ξ μ
  F : Filtration ℕ measurableΩ
  pre_query : ∀ t, F t = ⨆ i : Fin t, MeasurableSpace.comap (ξ i) measurableSeed
  G : E → Seed → E
  query_measurable : ∀ t (q : Ω → E), Measurable[F t] q →
    Measurable[F (t + 1)] (fun ω => G (q ω) (ξ t ω))
  noise : ∀ t (q : Ω → E), Measurable[F t] q →
    ConditionalNoise μ (F t) σ (fun ω => G (q ω) (ξ t ω) - gradient objective.f (q ω))

attribute [instance] ProblemInstance.normed ProblemInstance.innerProduct
  ProblemInstance.complete ProblemInstance.measurableE ProblemInstance.borelE
  ProblemInstance.measurableΩ ProblemInstance.probability ProblemInstance.measurableSeed

end TimeUniformSGD
