import TimeUniformSGD

set_option pp.universes true
set_option pp.proofs false
set_option format.width 110

#check @TimeUniformSGD.sufficiency_proved
#check @TimeUniformSGD.constructiveSufficiency_proved
#check @TimeUniformSGD.necessity_proved
#print TimeUniformSGD.SufficiencyStatement
#print TimeUniformSGD.ConstructiveSufficiencyStatement
#print TimeUniformSGD.NecessityStatement
#print TimeUniformSGD.Achievable
#print TimeUniformSGD.UniformCoverage
#print TimeUniformSGD.ValidBoundary
#print TimeUniformSGD.uniformEvent
#print TimeUniformSGD.ProblemInstance
#print TimeUniformSGD.AmbientAllowed
#print TimeUniformSGD.SmoothConvexObjective
#print TimeUniformSGD.ConditionalNoise
#print TimeUniformSGD.AdmissibleProfile
#print TimeUniformSGD.DyadicSummable
#print TimeUniformSGD.FrontierStatement
#print TimeUniformSGD.FrontierSetStatement
#print TimeUniformSGD.NoSmallestProfileStatement
#check @TimeUniformSGD.sgd_adapted
#check @TimeUniformSGD.oracleNoise_conditional
#check @TimeUniformSGD.ProblemInstance.seed_independent
#check @TimeUniformSGD.ProblemInstance.pre_query
#check @TimeUniformSGD.ProblemInstance.query_measurable
#check @TimeUniformSGD.OracleMeasurabilityAudit.seeds_independent
#check @TimeUniformSGD.OracleMeasurabilityAudit.evaluation_conditionalNoise
#check @TimeUniformSGD.OracleMeasurabilityAudit.evaluation_not_past_measurable
#print axioms TimeUniformSGD.ProblemInstance
#print axioms TimeUniformSGD.ConditionalNoise
#print axioms TimeUniformSGD.AmbientAllowed
#print axioms TimeUniformSGD.Achievable
#print axioms TimeUniformSGD.UniformCoverage
#print axioms TimeUniformSGD.ValidBoundary
#print axioms TimeUniformSGD.uniformEvent
#print axioms TimeUniformSGD.SufficiencyStatement
#print axioms TimeUniformSGD.NecessityStatement
#print axioms TimeUniformSGD.FrontierStatement
#print axioms TimeUniformSGD.FrontierSetStatement
#print axioms TimeUniformSGD.NoSmallestProfileStatement

namespace ModelQuantifierAudit
open TimeUniformSGD
universe uE uΩ uSeed

/-- Expand all operational quantifier/event/rate predicates, leaving ordinary
Mathlib operations and the separately printed ProblemInstance type intact. -/
def AchievableExpanded (h : ℕ+ → ℝ) : Prop :=
  ((∀ n, 0 < h n) ∧
    (∃ n₀ : ℕ+, ∀ m n : ℕ+, n₀ ≤ m → m ≤ n → h m ≤ h n) ∧
    Asymptotics.IsLittleO Filter.atTop h (fun n : ℕ+ => Real.sqrt (n : ℝ))) ∧
  ∀ L R σ : ℝ, 0 < L → 0 < R → 0 < σ →
    ∃ η : ℕ → ℝ, (∀ t, 0 ≤ η t) ∧
      ∀ α : ℝ, 0 < α → α < 1 → ∃ C : ℝ,
        ∀ P : ProblemInstance.{uE,uΩ,uSeed} L R σ,
          ENNReal.ofReal (1-α) ≤
            P.μ {ω | ∀ n : ℕ+, P.objective.f (sgd P η (n : ℕ) ω) - P.objective.f P.xstar ≤
              C * min 1 (h n / Real.sqrt (n : ℝ))}

theorem achievable_expansion (h : RateProfile) :
    Achievable.{uE,uΩ,uSeed} h ↔ AchievableExpanded.{uE,uΩ,uSeed} h := Iff.rfl

#print AchievableExpanded
#print achievable_expansion
#print axioms achievable_expansion
end ModelQuantifierAudit
