import TimeUniformSGD.Frontier
import TimeUniformSGD.Necessity.NecessityProof
import TimeUniformSGD.Audit.BoundaryConventions

namespace TimeUniformSGD
set_option autoImplicit false
universe uE uΩ uSeed

theorem frontier_proved : FrontierStatement.{uE,uΩ,uSeed} := by
  intro h hh
  constructor
  · intro ha
    obtain ⟨η, hη, hcov⟩ := ha.2 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨C, hC⟩ := hcov (1/2) (by norm_num) (by norm_num)
    obtain ⟨hpos, hb⟩ := positive_capped_constant hh.1 hC
    apply necessity_proved 1 1 1 (by norm_num) (by norm_num) (by norm_num)
      (1/2) (by norm_num) (by norm_num) h hh η hη
      (fun n => max C 1 * cappedRate h n) hb
    refine ⟨max C 1, hpos, 1, fun n _ => ?_⟩
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hpos.le
  · exact sufficiency_proved h hh

theorem frontierSet_proved : FrontierSetStatement.{uE,uΩ,uSeed} := by
  ext h
  change Achievable h ↔ AdmissibleProfile h ∧ DyadicSummable h
  constructor
  · intro hh
    exact ⟨hh.1, (frontier_proved h hh.1).mp hh⟩
  · rintro ⟨hh, hs⟩
    exact (frontier_proved h hh).mpr hs

end TimeUniformSGD
