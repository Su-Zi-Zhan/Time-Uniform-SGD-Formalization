import TimeUniformSGD.Necessity.EpochProbability

namespace TimeUniformSGD
set_option autoImplicit false
universe uE uΩ uSeed
open MeasureTheory ProbabilityTheory Filter

theorem epochCeiling_proved : EpochCeilingStatement.{uE,uΩ,uSeed} := by
  intro h L R σ α η b B n₀ hh
  have hmax := epochThreshold_eventually_max hh
  have hbound := boundary_le_epochEnvelope hh
  have htol := toleranceBound_proved h L R σ α η b B n₀ hh
  obtain ⟨hL,hR,hσ,hα,hα1,hprof,hη,hb,hB,henv⟩ := hh
  obtain ⟨c,hc,hclower⟩ := epochEnvelope_eventually_pos_lower hprof
  let D := ceilingConstant*(B/σ^2)*(L/((32/5:ℝ)*R^2))*c*(4*R*Real.sqrt (B*c/L))
  have hD : 0 < D := by have := ceilingConstant_pos; dsimp [D]; positivity
  let A := fun j => epochCeilingMass h σ B j / blockThreshold L R (epochRadius h L R B j)
  have hrad4 : ∀ᶠ j in atTop,
      16*R^2*epochEpsilon h B j/L ≤ (epochRadius h L R B j)^4 ∧
      (epochRadius h L R B j)^4 ≤ 64*R^2*epochEpsilon h B j/L := by
    filter_upwards [htol] with j hj
    have he : (epochRadius h L R B j)^4 = (sublevelRadiusSq L R (epochEpsilon h B j))^2 := by
      rw [show (epochRadius h L R B j)^4 = ((epochRadius h L R B j)^2)^2 by ring,
        epochRadius_sq hprof.1 hL hR hB]
    rw [he]
    exact hj
  have hAlower : ∀ᶠ j in atTop, D*(dyadicQuarter j/(j:ℝ)) ≤ A j := by
    filter_upwards [hclower,hrad4,eventually_ge_atTop (1:ℕ)] with j hjc hj4 hj
    have hl := ceiling_threshold_lower hL hR hσ hB hc (by omega) hjc
      (epochRadius_pos hprof.1 hL hR hB j) hj4.1
    change D*dyadicQuarter j/(j:ℝ) ≤ A j at hl
    rw [mul_div_assoc] at hl
    exact hl
  have hAlim : Tendsto A atTop atTop :=
    tendsto_atTop_mono' _ hAlower (dyadicQuarter_div_tendsto.const_mul_atTop hD)
  have hAMlim : Tendsto (fun j => A j* millsFactor (Real.sqrt ((Real.log 2/4)*(j:ℝ)))) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (quarter_mills_tendsto.const_mul_atTop hD)
    filter_upwards [hAlower,eventually_ge_atTop (1:ℕ)] with j hj hj1
    have hγj : 0 < (Real.log 2/4)*(j:ℝ) := by
      have : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    have hm := mul_le_mul_of_nonneg_right hj (millsFactor_pos (Real.sqrt_pos.mpr hγj)).le
    simpa only [mul_assoc] using hm
  have hprobLim : Tendsto (fun j => Real.exp (-(2/5:ℝ)*A j* millsFactor (Real.sqrt ((Real.log 2/4)*(j:ℝ)))))
      atTop (nhds 0) := by
    have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hAMlim.const_mul_atTop (by norm_num : (0:ℝ) < 2/5))
    convert ht using 1
    ext j
    congr 1
    dsimp only [Function.comp_def]
    ring
  have hsucc := fixedGaussian_success_measure.{uE,uΩ,uSeed} hL hR hσ η b hb
  filter_upwards [hmax,hbound,hrad4,hAlim.eventually (eventually_ge_atTop (2:ℝ)),
    hprobLim.eventually (gt_mem_nhds (sub_pos.mpr hα1)),eventually_ge_atTop (1:ℕ)] with j hjmax hjbound hj4 hjA hjprob hj
  by_contra hbad
  have hceil : epochCeilingMass h σ B j ≤ epochMass η j := (lt_of_not_ge hbad).le
  have hτ : 0 < blockThreshold L R (epochRadius h L R B j) := by
    have hβ := epochRadius_pos hprof.1 hL hR hB j
    unfold blockThreshold
    positivity
  have hH : 2*blockThreshold L R (epochRadius h L R B j) ≤ epochMass η j :=
    ((le_div_iff₀ hτ).mp hjA).trans hceil
  have hp := epoch_probability_bound.{uΩ} hL hR hσ hB hprof.1 η hη b (by omega)
    hjbound hjmax hH hceil hj4.2
  have hlt : ENNReal.ofReal (Real.exp (-(2/5:ℝ)*A j* millsFactor (Real.sqrt ((Real.log 2/4)*(j:ℝ))))) <
      ENNReal.ofReal (1-α) := (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hα1)).mpr hjprob
  exact (lt_irrefl _ ((hsucc.trans hp).trans_lt hlt))

end TimeUniformSGD
