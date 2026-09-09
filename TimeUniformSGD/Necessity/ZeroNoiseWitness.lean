import TimeUniformSGD.Necessity.LiftedReal
import TimeUniformSGD.Necessity.MarginalTransfer
import TimeUniformSGD.Probability.Coverage

namespace TimeUniformSGD
set_option autoImplicit false
universe uE uΩ uSeed
open MeasureTheory ProbabilityTheory

theorem conditionalNoise_zero {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hF : F ≤ mΩ) (σ : ℝ) :
    ConditionalNoise μ F σ (fun _ => (0 : E)) := by
  simp only [ConditionalNoise, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div, Real.exp_zero]
  refine ⟨integrable_zero _ _ _, integrable_const 1, ?_, ?_⟩
  · simp
  · simp only [condExp_const hF]
    exact Filter.Eventually.of_forall fun _ => Real.one_le_exp (by norm_num)

theorem iIndepFun_dirac {ι Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] (f : ∀ i, Ω → β i) (ω : Ω) :
    iIndepFun f (Measure.dirac ω) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  clear hsets
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [Set.biInter_insert, Finset.prod_insert hi, Measure.dirac_apply, Set.indicator_apply,
      Set.mem_inter_iff, Set.mem_preimage, Pi.one_apply] at *
    simp only [Set.mem_iInter, Set.mem_preimage] at ih
    by_cases hx : f i ω ∈ sets i <;> simp [hx, ih]

/-- The progress witness uses zero noise, with every model universe left arbitrary. -/
noncomputable def zeroNoiseFlatInstance {L R σ lam a initial : ℝ}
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
  Ω := ULift.{uΩ} Unit
  μ := Measure.dirac (ULift.up ())
  Seed := ULift.{uSeed} Unit
  ξ := fun _ _ => ULift.up ()
  seed_measurable _ := measurable_const
  seed_independent := iIndepFun_dirac _ _
  F := Filtration.const ℕ ⊥ bot_le
  pre_query _ := by simp
  G := fun x _ => gradient (liftedFlatObjective hlam hlamL ha).f x
  query_measurable t q hq := by
    letI : MeasurableSpace (ULift.{uΩ} Unit) := (Filtration.const ℕ ⊥ bot_le : Filtration ℕ inferInstance) (t + 1)
    exact Subsingleton.measurable
  noise t q _ := by
    simp only [sub_self]
    exact conditionalNoise_zero _ bot_le σ

theorem zeroNoiseFlat_sgd {L R σ lam a initial : ℝ}
    (hlam : 0 < lam) (hlamL : lam ≤ L) (ha : 0 < a) (hinitial : |initial| ≤ R)
    (η : Schedule) (n : ℕ) (ω : ULift.{uΩ} Unit) :
    sgd (zeroNoiseFlatInstance.{uE,uΩ,uSeed} (σ := σ) hlam hlamL ha hinitial) η n ω =
      ULift.up (flatIterate η (fun _ => 0) lam a initial n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sgd, ih]
    change _ - η n • gradient (fun y : ULift.{uE} ℝ => flatObjective lam a y.down) _ = _
    rw [liftedReal_gradient (fun y => (flat_hasDerivAt lam ha y).differentiableAt)]
    apply ULift.ext
    simp [flatIterate]

theorem validBoundary_zeroNoise_flat {L R σ lam a initial α : ℝ}
    (hlam : 0 < lam) (hlamL : lam ≤ L) (ha : 0 < a) (hinitial : |initial| ≤ R)
    (η : Schedule) (b : Boundary) (hα : α < 1)
    (hb : ValidBoundary.{uE,uΩ,uSeed} L R σ η α b) (n : ℕ+) :
    flatObjective lam a (flatIterate η (fun _ => 0) lam a initial n) ≤ b n := by
  let P := zeroNoiseFlatInstance.{uE,uΩ,uSeed} (σ := σ) hlam hlamL ha hinitial
  have he := hb.2 P
  have hmem : (ULift.up () : ULift.{uΩ} Unit) ∈ uniformEvent P η b := by
    by_contra hn
    have hz : P.μ (uniformEvent P η b) = 0 := by
      change Measure.dirac (ULift.up ()) (uniformEvent P η b) = 0
      rw [Measure.dirac_apply, Set.indicator_of_notMem hn]
    rw [hz] at he
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hα))) he
  have hh := hmem n
  change P.objective.f (sgd P η n (ULift.up ())) - P.objective.f P.xstar ≤ b n at hh
  rw [show sgd P η n (ULift.up ()) = _ from zeroNoiseFlat_sgd hlam hlamL ha hinitial η n _] at hh
  simpa [P, zeroNoiseFlatInstance, liftedFlatObjective, flat_zero lam ha] using hh

end TimeUniformSGD
