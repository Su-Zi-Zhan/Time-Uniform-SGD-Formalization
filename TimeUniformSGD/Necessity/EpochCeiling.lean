import TimeUniformSGD.Necessity.Context

namespace TimeUniformSGD

set_option autoImplicit false

universe uE uΩ uSeed

def DiminishingStepsStatement : Prop :=
  ∀ h L R σ α η b B n₀,
    NecessityHypotheses.{uE, uΩ, uSeed} h L R σ α η b B n₀ →
      Filter.Tendsto η Filter.atTop (nhds 0)

def ToleranceBoundStatement : Prop :=
  ∀ h L R σ α η b B n₀,
    NecessityHypotheses.{uE, uΩ, uSeed} h L R σ α η b B n₀ →
      ∀ᶠ j : ℕ in Filter.atTop,
        let eps := B * epochEnvelope h j / Real.sqrt (dyadicTime j : ℝ)
        16 * R ^ 2 * eps / L ≤ (sublevelRadiusSq L R eps) ^ 2 ∧
          (sublevelRadiusSq L R eps) ^ 2 ≤ 64 * R ^ 2 * eps / L

def EpochCeilingStatement : Prop :=
  ∀ h L R σ α η b B n₀,
    NecessityHypotheses.{uE, uΩ, uSeed} h L R σ α η b B n₀ →
      ∀ᶠ j : ℕ in Filter.atTop,
        epochMass η j ≤ ceilingConstant * (B / σ ^ 2) *
          (epochEnvelope h j * Real.sqrt (dyadicTime j : ℝ) / (j : ℝ))

end TimeUniformSGD
