import TimeUniformSGD.Probability.Oracle

namespace TimeUniformSGD

set_option autoImplicit false

noncomputable def sgd {L R σ : ℝ} (P : ProblemInstance L R σ) (η : Schedule) : ℕ → P.Ω → P.E
  | 0, _ => P.x0
  | t + 1, ω => sgd P η t ω - η t • P.G (sgd P η t ω) (P.ξ t ω)

noncomputable def gap {L R σ : ℝ} (P : ProblemInstance L R σ)
    (η : Schedule) (n : ℕ) (ω : P.Ω) : ℝ :=
  P.objective.f (sgd P η n ω) - P.objective.f P.xstar

noncomputable def oracleNoise {L R σ : ℝ} (P : ProblemInstance L R σ)
    (η : Schedule) (t : ℕ) (ω : P.Ω) : P.E :=
  P.G (sgd P η t ω) (P.ξ t ω) - gradient P.objective.f (sgd P η t ω)

end TimeUniformSGD
