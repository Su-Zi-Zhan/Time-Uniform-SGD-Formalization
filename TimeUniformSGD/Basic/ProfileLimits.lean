import TimeUniformSGD.Basic.StepSums
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Positivity

namespace TimeUniformSGD
set_option autoImplicit false
open Filter

def dyadicPNat (j : ℕ) : ℕ+ := ⟨dyadicTime j, dyadicTime_pos j⟩

theorem dyadicPNat_tendsto : Tendsto dyadicPNat atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  refine eventually_atTop.mpr ⟨(n:ℕ), fun j hj => ?_⟩
  change (n:ℕ) ≤ 2^j
  exact hj.trans (Nat.le_of_lt Nat.lt_two_pow_self)

theorem admissible_rate_tendsto_zero {h : RateProfile} (hh : AdmissibleProfile h) :
    Tendsto (rateEnvelope h) atTop (nhds 0) :=
  hh.2.2.tendsto_div_nhds_zero

end TimeUniformSGD
