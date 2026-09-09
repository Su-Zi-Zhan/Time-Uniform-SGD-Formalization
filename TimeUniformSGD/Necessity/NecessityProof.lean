import TimeUniformSGD.Necessity.Theorem
import TimeUniformSGD.Necessity.AmplificationProof
import TimeUniformSGD.Necessity.Riccati

namespace TimeUniformSGD
set_option autoImplicit false
universe uE uΩ uSeed
open Filter

theorem necessity_eventually_energy_pos {h L R σ α η b B n₀}
    (hh : NecessityHypotheses.{uE,uΩ,uSeed} h L R σ α η b B n₀) :
    ∀ᶠ j in atTop, 0 < dyadicEnergy η j := by
  have hm := dyadicPNat_tendsto.eventually (necessity_eventually_mass_ge hh)
  have hL := hh.1
  filter_upwards [hm] with j hj
  have hS : 0 < stepMass η (dyadicTime j) := (one_div_pos.mpr hL).trans_le hj
  have hcs := stepMass_sq_le η (dyadicTime j)
  have hN : (0:ℝ) < dyadicTime j := by exact_mod_cast dyadicTime_pos j
  change 0 < stepEnergy η (dyadicTime j)
  nlinarith [sq_pos_of_pos hS]

/-- The frozen class-wide necessity theorem, for an arbitrary nonnegative schedule. -/
theorem necessity_proved : NecessityStatement.{uE,uΩ,uSeed} := by
  intro L R σ hL hR hσ α hα hα1 h hprof η hη b hb henv
  obtain ⟨B,hB,n₀,hn₀⟩ := henv
  have hh : NecessityHypotheses.{uE,uΩ,uSeed} h L R σ α η b B n₀ :=
    ⟨hL,hR,hσ,hα,hα1,hprof,hη,hb,hB,hn₀⟩
  have hamp := energyAmplification_proved h L R σ α η b B n₀ hh
  obtain ⟨Cp,Cq,hupper⟩ := stepUpperBound_proved h L R σ α η b B n₀ hh
  obtain ⟨m,hmamp,hmp⟩ := (hamp.and (necessity_eventually_energy_pos hh)).exists
  let κ := (Real.sqrt 2-1)^2*((normalQuantile α)^4*σ^4/(2^12*B^2))
  let a := (2-Real.sqrt 2)*dyadicEnergy η m
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hslo : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hshi : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hz := (normalQuantile_spec hα hα1).1
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have ha : 0 < a := mul_pos (sub_pos.mpr hshi) hmp
  have hsum : Summable (fun j => 1/(epochProfile h j)^2) := by
    apply riccatiSummability_proved (dyadicEnergy η) (epochProfile h)
      (fun j => hprof.1 (dyadicPNat j)) κ a hκ ha m hmamp
    refine ⟨Cq*(B^2/σ^4),?_⟩
    filter_upwards [hupper] with j hj
    convert hj.2 using 1 <;> try rfl
    ring
  have hshift := (summable_nat_add_iff 1).mpr hsum
  exact hshift

end TimeUniformSGD
