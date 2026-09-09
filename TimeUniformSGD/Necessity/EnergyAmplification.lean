import TimeUniformSGD.Necessity.Context

namespace TimeUniformSGD

set_option autoImplicit false

universe uE uΩ uSeed

def StepUpperBoundStatement : Prop :=
  ∀ h L R σ α η b B n₀,
    NecessityHypotheses.{uE, uΩ, uSeed} h L R σ α η b B n₀ →
      ∃ Cp Cq : ℝ, ∀ᶠ j : ℕ in Filter.atTop,
        normalizedMass η j ≤ Cp * (B / σ ^ 2) * (epochProfile h j / (j : ℝ)) ∧
        dyadicEnergy η j ≤ Cq * (B ^ 2 / σ ^ 4) * ((epochProfile h j) ^ 2 / (j : ℝ))

def EnergyAmplificationStatement : Prop :=
  ∀ h L R σ α η b B n₀,
    NecessityHypotheses.{uE, uΩ, uSeed} h L R σ α η b B n₀ →
      ∀ᶠ m : ℕ in Filter.atTop, ∀ J : ℕ, m < J →
        (2 - Real.sqrt 2) * dyadicEnergy η m +
          (Real.sqrt 2 - 1) ^ 2 * ((normalQuantile α) ^ 4 * σ ^ 4 / (2 ^ 12 * B ^ 2)) *
            (∑ j ∈ Finset.Ico (m + 1) J, (dyadicEnergy η j) ^ 2 / (epochProfile h j) ^ 2) ≤
          dyadicEnergy η J

end TimeUniformSGD
