import TimeUniformSGD.Probability.Coverage

namespace TimeUniformSGD

set_option autoImplicit false

universe uE uΩ uSeed

/-- Source: thm:necessity, including confidence-dependent schedules and an eventual envelope. -/
def NecessityStatement : Prop :=
  ∀ L R σ : ℝ, 0 < L → 0 < R → 0 < σ →
    ∀ α : ℝ, 0 < α → α < 1 →
      ∀ h : RateProfile, AdmissibleProfile h →
        ∀ η : Schedule, NonnegativeSchedule η →
          ∀ b : Boundary, ValidBoundary.{uE, uΩ, uSeed} L R σ η α b →
            (∃ B : ℝ, 0 < B ∧ ∃ n₀ : ℕ+,
              ∀ n : ℕ+, n₀ ≤ n → b n ≤ B * rateEnvelope h n) →
            DyadicSummable h

end TimeUniformSGD
