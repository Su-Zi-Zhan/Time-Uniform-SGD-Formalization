import TimeUniformSGD.Necessity.Context

namespace TimeUniformSGD

set_option autoImplicit false

universe uE uΩ uSeed

def ProgressObstructionStatement : Prop :=
  ∀ h L R σ α η b B n₀,
    NecessityHypotheses.{uE, uΩ, uSeed} h L R σ α η b B n₀ → ∀ n : ℕ+,
      R ^ 2 / 16 * (if stepMass η n = 0 then L else min L (1 / stepMass η n)) ≤ b n

def EnergyObstructionStatement : Prop :=
  ∀ h L R σ α η b B n₀,
    NecessityHypotheses.{uE, uΩ, uSeed} h L R σ α η b B n₀ → ∀ n : ℕ+,
      1 / L ≤ stepMass η n →
      (normalQuantile α) ^ 2 * σ ^ 2 / 64 * (stepEnergy η n / stepMass η n) ≤ b n

def StepLowerBoundStatement : Prop :=
  ∀ h L R σ α η b B n₀,
    NecessityHypotheses.{uE, uΩ, uSeed} h L R σ α η b B n₀ →
      ∀ᶠ j : ℕ in Filter.atTop,
        (normalQuantile α) ^ 2 * σ ^ 2 / (64 * B) *
          (dyadicEnergy η j / epochProfile h j) ≤ normalizedMass η j

end TimeUniformSGD
