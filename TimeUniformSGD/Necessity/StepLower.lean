import TimeUniformSGD.Necessity.Progress
import TimeUniformSGD.Necessity.EnergyObstruction
import TimeUniformSGD.Basic.ProfileLimits

namespace TimeUniformSGD
set_option autoImplicit false
universe uE uΩ uSeed
open Filter

theorem necessity_boundary_tendsto_zero {h L R σ α η b B n₀}
    (hh : NecessityHypotheses.{uE,uΩ,uSeed} h L R σ α η b B n₀) :
    Tendsto b atTop (nhds 0) := by
  obtain ⟨hL,hR,hσ,hα,hα1,hh,hη,hb,hB,henv⟩ := hh
  have ht : Tendsto (fun n => B * rateEnvelope h n) atTop (nhds 0) := by
    simpa only [mul_zero] using (admissible_rate_tendsto_zero hh).const_mul B
  apply squeeze_zero' (Eventually.of_forall fun n => (hb.1 n).le) _ ht
  exact eventually_atTop.mpr ⟨n₀, henv⟩

theorem necessity_eventually_mass_ge {h L R σ α η b B n₀}
    (hh : NecessityHypotheses.{uE,uΩ,uSeed} h L R σ α η b B n₀) :
    ∀ᶠ n : ℕ+ in atTop, 1/L ≤ stepMass η n := by
  have ht := necessity_boundary_tendsto_zero hh
  have hp := progressObstruction_proved h L R σ α η b B n₀ hh
  obtain ⟨hL,hR,hσ,hα,hα1,hh,hη,hb,hB,henv⟩ := hh
  have he := ht.eventually (gt_mem_nhds (show (0:ℝ) < R^2/16*L by positivity))
  filter_upwards [he] with n hn
  by_contra hbad
  have hSlt : stepMass η n < 1/L := lt_of_not_ge hbad
  have hc : (if stepMass η n = 0 then L else min L (1/stepMass η n)) = L := by
    split_ifs with hz
    · rfl
    · rw [min_eq_left]
      have hSpos := lt_of_le_of_ne (stepMass_nonneg η hη n) (Ne.symm hz)
      simpa only [one_div_one_div] using one_div_le_one_div_of_le hSpos hSlt.le
  have hpn := hp n
  rw [hc] at hpn
  exact not_lt_of_ge hpn hn

theorem stepLowerBound_proved : StepLowerBoundStatement.{uE,uΩ,uSeed} := by
  intro h L R σ α η b B n₀ hh
  have hmass := dyadicPNat_tendsto.eventually (necessity_eventually_mass_ge hh)
  have henergy := energyObstruction_proved h L R σ α η b B n₀ hh
  obtain ⟨hL,hR,hσ,hα,hα1,hh,hη,hb,hB,henv⟩ := hh
  have hstart : ∀ᶠ j in atTop, n₀ ≤ dyadicPNat j := dyadicPNat_tendsto.eventually (eventually_ge_atTop n₀)
  filter_upwards [hmass,hstart] with j hSj hj
  have hc := (henergy (dyadicPNat j) hSj).trans (henv (dyadicPNat j) hj)
  have hS : 0 < stepMass η (dyadicTime j) := (one_div_pos.mpr hL).trans_le hSj
  have hn : (0:ℝ) < dyadicTime j := by exact_mod_cast dyadicTime_pos j
  have hsqrt := Real.sqrt_pos.mpr hn
  have hprof : 0 < epochProfile h j := hh.1 (dyadicPNat j)
  change (normalQuantile α)^2 * σ^2 /64 * (dyadicEnergy η j / stepMass η (dyadicTime j)) ≤
    B * (epochProfile h j / Real.sqrt (dyadicTime j:ℝ)) at hc
  have hmul := mul_le_mul_of_nonneg_right hc (mul_pos hS hsqrt).le
  have he : (normalQuantile α)^2 * σ^2 * dyadicEnergy η j * Real.sqrt (dyadicTime j:ℝ) ≤
      64 * B * epochProfile h j * stepMass η (dyadicTime j) := by
    field_simp [hS.ne', hsqrt.ne'] at hmul
    nlinarith only [hmul]
  rw [normalizedMass]
  apply (le_div_iff₀ hsqrt).mpr
  rw [show (normalQuantile α)^2 * σ^2 / (64*B) * (dyadicEnergy η j / epochProfile h j) *
      Real.sqrt (dyadicTime j:ℝ) = ((normalQuantile α)^2 * σ^2 * dyadicEnergy η j *
        Real.sqrt (dyadicTime j:ℝ)) / (64*B*epochProfile h j) by ring]
  apply (div_le_iff₀ (by positivity : 0 < 64*B*epochProfile h j)).mpr
  nlinarith only [he]

end TimeUniformSGD
