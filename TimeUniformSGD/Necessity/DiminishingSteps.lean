import TimeUniformSGD.Necessity.FixedGaussian
import TimeUniformSGD.Necessity.GaussianSmallBall
import TimeUniformSGD.Necessity.StepLower
import TimeUniformSGD.Necessity.EpochCeiling

namespace TimeUniformSGD
set_option autoImplicit false
universe uE uΩ uSeed
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

theorem gaussianInnovation_indep_past (v : ℝ≥0) (t : ℕ) (X : GaussianSample.{uΩ} → ℝ)
    (hX : Measurable[preQueryFiltration gaussianSeed.{uΩ,uSeed} gaussianSeed_measurable t] X) :
    IndepFun X (gaussianInnovation t) (gaussianSequenceMeasure v) := by
  have hi := seed_indep_preQuery gaussianSeed.{uΩ,uSeed} gaussianSeed_measurable
    (gaussianSequenceMeasure v) (gaussianSeed_independent v) t
  have hz : Measurable[MeasurableSpace.comap (gaussianSeed.{uΩ,uSeed} t) inferInstance]
      (gaussianInnovation t) := by
    letI : MeasurableSpace GaussianSample.{uΩ} := MeasurableSpace.comap (gaussianSeed.{uΩ,uSeed} t) inferInstance
    exact measurable_down.comp (comap_measurable (gaussianSeed t))
  exact indep_of_indep_of_le hi.symm hX.comap_le hz.comap_le

theorem fixedGaussian_step_bound {L R σ α : ℝ} (hL : 0 < L) (hR : 0 < R) (hσ : 0 < σ)
    (hα1 : α < 1) (η : Schedule) (hη : NonnegativeSchedule η) (b : Boundary)
    (hb : ValidBoundary.{uE,uΩ,uSeed} L R σ η α b) (t : ℕ) :
    η t ≤ 2 * Real.sqrt (sublevelRadiusSq L R (b (Nat.succPNat t))) /
      ((1-α)*Real.sqrt (2*Real.pi*(fixedGaussianVariance σ:ℝ))) := by
  let v := fixedGaussianVariance σ
  let P := fixedGaussianInstance.{uE,uΩ,uSeed} hL hR hσ
  let Y := fixedGaussianProcess.{uΩ} L R η
  let r := Real.sqrt (sublevelRadiusSq L R (b (Nat.succPNat t)))
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : 0 < Real.sqrt (2*Real.pi*(v:ℝ)) := Real.sqrt_pos.mpr (by
    have hv : (0:ℝ) < v := fixedGaussianVariance_pos hσ
    positivity)
  have ha : 0 < 1-α := sub_pos.mpr hα1
  by_cases hη0 : η t = 0
  · rw [hη0]
    positivity
  have hηpos : 0 < η t := lt_of_le_of_ne (hη t) (Ne.symm hη0)
  let A : GaussianSample.{uΩ} → ℝ := fun ω => Y t ω - η t * deriv (flatObjective (L/2) R) (Y t ω)
  have hY := fixedGaussianProcess_adapted.{uE,uΩ,uSeed} hL hR hσ η t
  have hd : Continuous (deriv (flatObjective (L/2) R)) := by
    rw [funext (flat_deriv (L/2) hR)]
    exact continuous_iff_continuousAt.mpr fun y => (flatSlope_hasDerivAt (L/2) hR y).continuousAt
  have hA : Measurable[P.F t] A := by
    letI : MeasurableSpace GaussianSample.{uΩ} := P.F t
    exact hY.sub ((hd.measurable.comp hY).const_mul (η t))
  have hi := gaussianInnovation_indep_past.{uΩ,uSeed} v t A hA
  have hsmall := independent_gaussian_smallBall (gaussianSequenceMeasure v) A (gaussianInnovation t)
    (hA.mono (P.F.le t) le_rfl) (gaussianInnovation_measurable t) hi
    (fixedGaussianVariance_pos hσ) (gaussianInnovation_law v t) hηpos hr
  have hrec : ∀ ω, Y (t+1) ω = A ω - η t * gaussianInnovation t ω := by
    intro ω
    dsimp only [Y, fixedGaussianProcess, flatIterate, A]
    ring
  have hc := fixedGaussian_success_measure.{uE,uΩ,uSeed} hL hR hσ η b hb
  have hsub : fixedGaussianSuccess L R η b ⊆ {ω | |A ω-η t*gaussianInnovation t ω| ≤ r} := by
    intro ω hω
    have hh := (fixedWitness_sublevel_iff L R (b (Nat.succPNat t)) (Y (t+1) ω) hL hR
      (hb.1 _).le).mp (hω (Nat.succPNat t))
    have hrad : 0 ≤ sublevelRadiusSq L R (b (Nat.succPNat t)) := by
      unfold sublevelRadiusSq
      have := (hb.1 (Nat.succPNat t)).le
      positivity
    have hr2 : r^2 = sublevelRadiusSq L R (b (Nat.succPNat t)) := Real.sq_sqrt hrad
    change |A ω-η t*gaussianInnovation t ω| ≤ r
    rw [← hrec]
    nlinarith only [hh,hr2,hr,abs_nonneg (Y (t+1) ω)]
  have hprob := (hc.trans (measure_mono hsub)).trans hsmall
  have hh := ENNReal.toReal_mono (by simp : ENNReal.ofReal (2*r/(η t*Real.sqrt (2*Real.pi*(v:ℝ)))) ≠ ⊤) hprob
  rw [ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal (by positivity)] at hh
  have hmul := (le_div_iff₀ (mul_pos hηpos hs)).mp hh
  apply (le_div_iff₀ (mul_pos ha hs)).mpr
  nlinarith only [hmul]

theorem diminishingSteps_proved : DiminishingStepsStatement.{uE,uΩ,uSeed} := by
  intro h L R σ α η b B n₀ hh
  have hbzero := necessity_boundary_tendsto_zero hh
  obtain ⟨hL,hR,hσ,hα,hα1,hh,hη,hb,hB,henv⟩ := hh
  have hsucc : Tendsto Nat.succPNat atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    exact eventually_atTop.mpr ⟨(n:ℕ), fun t ht => by change (n:ℕ) ≤ t+1; omega⟩
  have hbt := hbzero.comp hsucc
  have hradius : Tendsto (fun t => Real.sqrt (sublevelRadiusSq L R (b (Nat.succPNat t)))) atTop (nhds 0) := by
    have hc : Continuous (fun u : ℝ => Real.sqrt (sublevelRadiusSq L R u)) := by
      unfold sublevelRadiusSq
      fun_prop
    simpa [sublevelRadiusSq, Function.comp_def] using hc.continuousAt.tendsto.comp hbt
  have hlim : Tendsto (fun t => 2 * Real.sqrt (sublevelRadiusSq L R (b (Nat.succPNat t))) /
      ((1-α)*Real.sqrt (2*Real.pi*(fixedGaussianVariance σ:ℝ)))) atTop (nhds 0) := by
    simpa using (hradius.const_mul 2).div_const ((1-α)*Real.sqrt (2*Real.pi*(fixedGaussianVariance σ:ℝ)))
  exact squeeze_zero (fun t => hη t) (fixedGaussian_step_bound hL hR hσ hα1 η hη b hb) hlim

end TimeUniformSGD
