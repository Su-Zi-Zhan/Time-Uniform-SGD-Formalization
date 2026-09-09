import TimeUniformSGD.Optimization.SGD

namespace TimeUniformSGD

set_option autoImplicit false

universe uE uΩ uSeed

open MeasureTheory ProbabilityTheory

abbrev Boundary := ℕ+ → ℝ

def PositiveBoundary (b : Boundary) : Prop := ∀ n, 0 < b n

def uniformEvent {L R σ : ℝ} (P : ProblemInstance L R σ)
    (η : Schedule) (b : Boundary) : Set P.Ω :=
  {ω | ∀ n : ℕ+, gap P η (n : ℕ) ω ≤ b n}

/-- Every instance has one event controlling every positive time. -/
def UniformCoverage (L R σ : ℝ) (η : Schedule) (α : ℝ) (b : Boundary) : Prop :=
  ∀ P : ProblemInstance.{uE, uΩ, uSeed} L R σ,
    ENNReal.ofReal (1 - α) ≤ P.μ (uniformEvent P η b)

/-- Definition 2.2, in the context L,R,σ>0, 0<α<1, η≥0.
The positive convention for the printed ℝ₊ is explicit; see audit G9. -/
def ValidBoundary (L R σ : ℝ) (η : Schedule) (α : ℝ) (b : Boundary) : Prop :=
  PositiveBoundary b ∧ UniformCoverage.{uE, uΩ, uSeed} L R σ η α b

/-- Definition 2.3. The schedule precedes α, and C precedes the instance. -/
def Achievable (h : RateProfile) : Prop :=
  AdmissibleProfile h ∧
  ∀ L R σ : ℝ, 0 < L → 0 < R → 0 < σ →
    ∃ η : Schedule, NonnegativeSchedule η ∧
      ∀ α : ℝ, 0 < α → α < 1 →
        ∃ C : ℝ, UniformCoverage.{uE, uΩ, uSeed} L R σ η α (fun n => C * cappedRate h n)

end TimeUniformSGD
