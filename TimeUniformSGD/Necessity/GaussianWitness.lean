import TimeUniformSGD.Necessity.GaussianNoise
import TimeUniformSGD.Necessity.MarginalTransfer
import TimeUniformSGD.Probability.Coverage

namespace TimeUniformSGD
set_option autoImplicit false
universe uE uΩ uSeed
open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable def gaussianFlatInstance {L R σ lam a initial : ℝ} {v : ℝ≥0}
    (hσ : 0 < σ) (hv : 0 < v) (hvar : (v : ℝ) ≤ gaussianVarianceFactor * σ^2)
    (hlam : 0 < lam) (hlamL : lam ≤ L) (ha : 0 < a) (hinitial : |initial| ≤ R) :
    ProblemInstance.{uE,uΩ,uSeed} L R σ where
  E := ULift.{uE} ℝ
  ambient := liftedReal_ambient
  objective := liftedFlatObjective hlam hlamL ha
  x0 := ULift.up initial
  xstar := 0
  minimizes x := by
    change flatObjective lam a 0 ≤ flatObjective lam a x.down
    rw [flat_zero lam ha]
    exact flat_nonneg hlam x.down
  initial_distance := by simpa using hinitial
  Ω := GaussianSample.{uΩ}
  μ := gaussianSequenceMeasure v
  Seed := ULift.{uSeed} ℝ
  ξ := gaussianSeed
  seed_measurable := gaussianSeed_measurable
  seed_independent := gaussianSeed_independent v
  F := preQueryFiltration gaussianSeed gaussianSeed_measurable
  pre_query _ := rfl
  G := fun x s => gradient (liftedFlatObjective hlam hlamL ha).f x + ULift.up s.down
  query_measurable t q hq := by
    have hf : Differentiable ℝ (flatObjective lam a) := fun y => (flat_hasDerivAt lam ha y).differentiableAt
    have hd : Continuous (deriv (flatObjective lam a)) := by
      have he := funext (flat_deriv lam ha)
      rw [he]
      exact continuous_iff_continuousAt.mpr fun y => (flatSlope_hasDerivAt lam ha y).continuousAt
    have hg : Continuous (gradient (liftedFlatObjective hlam hlamL ha).f) := by
      change Continuous (gradient (fun x : ULift.{uE} ℝ => flatObjective lam a x.down))
      simp only [funext (liftedReal_gradient hf)]
      exact continuous_uliftUp.comp (hd.comp continuous_uliftDown)
    let F := preQueryFiltration gaussianSeed.{uΩ,uSeed} gaussianSeed_measurable
    have hs := seed_preQuery_measurable gaussianSeed.{uΩ,uSeed} gaussianSeed_measurable t
    letI : MeasurableSpace GaussianSample.{uΩ} := F (t+1)
    exact (hg.measurable.comp (hq.mono (F.mono (Nat.le_succ t)) le_rfl)).add
      (measurable_up.comp (measurable_down.comp hs))
  noise t q hq := by
    simp only [add_sub_cancel_left]
    exact gaussianInnovation_conditionalNoise hσ hv hvar t

theorem gaussianFlat_sgd {L R σ lam a initial : ℝ} {v : ℝ≥0}
    (hσ : 0 < σ) (hv : 0 < v) (hvar : (v : ℝ) ≤ gaussianVarianceFactor * σ^2)
    (hlam : 0 < lam) (hlamL : lam ≤ L) (ha : 0 < a) (hinitial : |initial| ≤ R)
    (η : Schedule) (n : ℕ) (ω : GaussianSample.{uΩ}) :
    sgd (gaussianFlatInstance.{uE,uΩ,uSeed} hσ hv hvar hlam hlamL ha hinitial) η n ω =
      ULift.up (flatIterate η (fun t => gaussianInnovation t ω) lam a initial n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sgd, ih]
    change _ - η n • (gradient (fun y : ULift.{uE} ℝ => flatObjective lam a y.down) _ + _) = _
    rw [liftedReal_gradient (fun y => (flat_hasDerivAt lam ha y).differentiableAt)]
    rfl

theorem validBoundary_gaussian_flat {L R σ lam a initial α : ℝ} {v : ℝ≥0}
    (hσ : 0 < σ) (hv : 0 < v) (hvar : (v : ℝ) ≤ gaussianVarianceFactor * σ^2)
    (hlam : 0 < lam) (hlamL : lam ≤ L) (ha : 0 < a) (hinitial : |initial| ≤ R)
    (η : Schedule) (b : Boundary) (hb : ValidBoundary.{uE,uΩ,uSeed} L R σ η α b) (n : ℕ+) :
    ENNReal.ofReal (1-α) ≤ (gaussianSequenceMeasure.{uΩ} v)
      {ω | flatObjective lam a (flatIterate η (fun t => gaussianInnovation t ω) lam a initial n) ≤ b n} := by
  let P := gaussianFlatInstance.{uE,uΩ,uSeed} hσ hv hvar hlam hlamL ha hinitial
  apply (hb.2 P).trans (measure_mono _)
  intro ω hω
  have hh := hω n
  change P.objective.f (sgd P η n ω) - P.objective.f P.xstar ≤ b n at hh
  rw [show sgd P η n ω = _ from gaussianFlat_sgd hσ hv hvar hlam hlamL ha hinitial η n ω] at hh
  change flatObjective lam a (flatIterate η (fun t => gaussianInnovation t ω) lam a initial n) ≤ b n
  simpa [P, gaussianFlatInstance, liftedFlatObjective, flat_zero lam ha] using hh

theorem validBoundary_gaussian_quadratic {L R σ lam initial α : ℝ} {v : ℝ≥0}
    (hL : 0 < L) (hσ : 0 < σ) (hv : 0 < v) (hvar : (v : ℝ) ≤ gaussianVarianceFactor * σ^2)
    (hlam : 0 < lam) (hlamL : lam ≤ L) (hinitial : |initial| ≤ R)
    (η : Schedule) (hη : NonnegativeSchedule η) (b : Boundary)
    (hb : ValidBoundary.{uE,uΩ,uSeed} L R σ η α b) (n : ℕ+)
    (hsmall : lam * stepMass η n ≤ 1/2) :
    ENNReal.ofReal (1-α) ≤ (gaussianSequenceMeasure.{uΩ} v)
      {ω | quadraticObjective lam (quadraticIterate η (fun t => gaussianInnovation t ω) lam initial n) ≤ b n} := by
  apply marginalFlatTransfer_proved _ _ L lam hL hlam hlamL η gaussianInnovation hη
    gaussianInnovation_measurable initial (b n) α n hsmall
  intro a ha
  exact validBoundary_gaussian_flat hσ hv hvar hlam hlamL ha hinitial η b hb n

end TimeUniformSGD
