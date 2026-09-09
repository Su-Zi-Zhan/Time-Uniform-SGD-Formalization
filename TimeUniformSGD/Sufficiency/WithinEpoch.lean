import TimeUniformSGD.Sufficiency.EpochBounds
import TimeUniformSGD.Probability.Restart
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace TimeUniformSGD

set_option autoImplicit false
universe uE uΩ uSeed
open MeasureTheory ProbabilityTheory

theorem measure_finset_inter_lower {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Type*} (s : Finset ι)
    (A : ι → Set Ω) (p : ι → ℝ) (hm : ∀ i, MeasurableSet (A i))
    (hp : ∀ i, ENNReal.ofReal (1 - p i) ≤ μ (A i)) :
    ENNReal.ofReal (1 - ∑ i ∈ s, p i) ≤ μ (⋂ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.set_biInter_insert]
    have hh := measure_inter_lower (hm i) ih (hp i)
    simpa only [Set.inter_comm, show 1 - ∑ j ∈ s, p j + (1 - p i) - 1 =
      1 - (p i + ∑ j ∈ s, p j) by ring] using hh

theorem measure_countable_inter_lower {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A : ℕ → Set Ω) (p : ℕ → ℝ)
    (hm : ∀ i, MeasurableSet (A i)) (hp0 : ∀ i, 0 ≤ p i) (hs : Summable p)
    (hp : ∀ i, ENNReal.ofReal (1 - p i) ≤ μ (A i)) :
    ENNReal.ofReal (1 - ∑' i, p i) ≤ μ (⋂ i, A i) := by
  let B := fun n => ⋂ i ∈ Finset.range n, A i
  have hB n : MeasurableSet (B n) := (Finset.range n).measurableSet_biInter fun i _ => hm i
  have hmono : Antitone B := by
    intro n m hnm ω hω
    simp only [B, Set.mem_iInter] at *
    exact fun i hi => hω i (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hnm))
  have he : (⋂ i, A i) = ⋂ n, B n := by
    ext ω
    simp only [B, Set.mem_iInter]
    exact ⟨fun h n i _ => h i, fun h i => h (i + 1) i (Finset.mem_range.mpr (by omega))⟩
  rw [he, hmono.measure_iInter (fun n => (hB n).nullMeasurableSet) ⟨0, measure_ne_top μ _⟩]
  apply le_iInf
  intro n
  exact (ENNReal.ofReal_le_ofReal (sub_le_sub_left
    (hs.sum_le_tsum (Finset.range n) (fun i _ => hp0 i)) 1)).trans
      (measure_finset_inter_lower (Finset.range n) A p hm hp)

theorem restartEvent_measurable {L R σ : ℝ} (P : ProblemInstance L R σ)
    (η : Schedule) (m : ℕ) (r : ℕ+) (γ δ : ℝ) (y : P.Ω → P.E)
    (hy : Measurable y) : MeasurableSet (restartEvent P η m r γ δ y) := by
  have hx n : Measurable (sgd P η n) := (sgd_adapted P η n).mono (P.F.le n) le_rfl
  have hf := P.objective.differentiable.continuous.measurable
  apply measurableSet_le ((hf.comp (hx _)).sub (hf.comp hy))
  unfold sqDistance
  fun_prop

theorem restart_measure {L R σ : ℝ} (hL : 0 < L) (hR : 0 < R) (hσ : 0 < σ)
    (P : ProblemInstance L R σ) (η : Schedule) (hη : NonnegativeSchedule η)
    (m : ℕ) (r : ℕ+) {γ δ : ℝ} (hγ : 0 < γ) (hsmall : γ ≤ 1 / (2 * L))
    (hconst : ∀ t, m ≤ t → t < m + (r : ℕ) → η t = γ)
    (y : P.Ω → P.E) (hy : Measurable[P.F m] y) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ENNReal.ofReal (1 - δ) ≤ P.μ (restartEvent P η m r γ δ y) :=
  measure_ge_of_condExp_indicator_ge (restartEvent_measurable P η m r γ δ y (hy.mono (P.F.le m) le_rfl))
    (P.F.le m) (restart_proved L R σ hL hR hσ P η hη m r γ hγ hsmall hconst y hy δ hδ0 hδ1)

noncomputable def epochComparator {L R σ : ℝ} (P : ProblemInstance L R σ)
    (η : Schedule) (j r : ℕ) : P.Ω → P.E :=
  if 2 * r < dyadicTime j then sgd P η (dyadicTime j) else fun _ => P.xstar

def epochRestartEvent {L R σ : ℝ} (P : ProblemInstance L R σ) (h : RateProfile)
    (α : ℝ) (j : ℕ) : Set P.Ω :=
  ⋂ r : Fin (dyadicTime j), restartEvent P (dyadicSchedule h L R σ) (dyadicTime j)
    ⟨r.val + 1, by omega⟩ (epochStep h R σ j) (restartFailure α j)
    (epochComparator P (dyadicSchedule h L R σ) j (r.val + 1))

theorem epochComparator_measurable {L R σ : ℝ} (P : ProblemInstance L R σ)
    (η : Schedule) (j r : ℕ) : Measurable[P.F (dyadicTime j)] (epochComparator P η j r) := by
  unfold epochComparator
  split_ifs
  · exact sgd_adapted P η _
  · exact measurable_const

theorem epochRestartEvent_measurable {L R σ : ℝ} (P : ProblemInstance L R σ)
    (h : RateProfile) (α : ℝ) (j : ℕ) : MeasurableSet (epochRestartEvent P h α j) :=
  MeasurableSet.iInter fun r => restartEvent_measurable P _ _ _ _ _ _
    ((epochComparator_measurable P _ _ _).mono (P.F.le _) le_rfl)

theorem restartFailure_bounds {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (j : ℕ) :
    0 < restartFailure α j ∧ restartFailure α j < 1 := by
  have hp : (1 : ℝ) ≤ 2 ^ (2 * (j + 1)) := one_le_pow₀ (by norm_num)
  unfold restartFailure
  constructor
  · positivity
  · apply (div_lt_one (by positivity)).mpr
    linarith

theorem epochRestartEvent_measure {h : RateProfile} (hh : AdmissibleProfile h) (hs : DyadicSummable h)
    {L R σ α : ℝ} (hL : 0 < L) (hR : 0 < R) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α < 1)
    (P : ProblemInstance L R σ) {j : ℕ} (hj : firstActiveEpoch h L R σ ≤ j) :
    ENNReal.ofReal (1 - (dyadicTime j : ℝ) * restartFailure α j) ≤ P.μ (epochRestartEvent P h α j) := by
  let A := fun r : Fin (dyadicTime j) => restartEvent P (dyadicSchedule h L R σ) (dyadicTime j)
    ⟨r.val + 1, by omega⟩ (epochStep h R σ j) (restartFailure α j)
    (epochComparator P (dyadicSchedule h L R σ) j (r.val + 1))
  have hγ := active_epochStep_bounds hh hs hL hR hσ hj
  have hδ := restartFailure_bounds hα0 hα1 j
  have hm r : MeasurableSet (A r) := restartEvent_measurable P _ _ _ _ _ _
    ((epochComparator_measurable P _ _ _).mono (P.F.le _) le_rfl)
  have hp r : ENNReal.ofReal (1 - restartFailure α j) ≤ P.μ (A r) := by
    apply restart_measure hL hR hσ P _ (fun t => (dyadicSchedule_bounds hh hs hL hR hσ t).1)
      _ _ hγ.1 hγ.2 _ _ (epochComparator_measurable P _ _ _) hδ.1 hδ.2
    intro t ht ht'
    apply dyadicSchedule_on_epoch hj ht
    rw [dyadicTime_succ]
    have := r.isLt
    change t < dyadicTime j + (r.val + 1) at ht'
    omega
  simpa [epochRestartEvent, A] using measure_finset_inter_lower Finset.univ A
    (fun _ => restartFailure α j) hm hp

theorem all_epochRestartEvent_measure {h : RateProfile} (hh : AdmissibleProfile h) (hs : DyadicSummable h)
    {L R σ α : ℝ} (hL : 0 < L) (hR : 0 < R) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α < 1)
    (P : ProblemInstance L R σ) :
    ENNReal.ofReal (1 - α / 2) ≤ P.μ (⋂ k, epochRestartEvent P h α (firstActiveEpoch h L R σ + k)) := by
  have hc := confidenceAllocation_proved α hα0 hα1 (firstActiveEpoch h L R σ)
  apply (ENNReal.ofReal_le_ofReal (sub_le_sub_left hc.2 1)).trans
  apply measure_countable_inter_lower _ _ (fun k => epochRestartEvent_measurable P h α _)
    (fun k => mul_nonneg (Nat.cast_nonneg _) (restartFailure_bounds hα0 hα1 _).1.le) hc.1
  intro k
  exact epochRestartEvent_measure hh hs hL hR hσ hα0 hα1 P (by omega)

noncomputable def epochRate (h : RateProfile) (j : ℕ) : ℝ :=
  epochProfile h j / Real.sqrt (dyadicTime j : ℝ)

noncomputable def epochNoiseConstant (h : RateProfile) (j0 : ℕ) (α : ℝ) : ℝ :=
  (epochK1 h j0 + epochK2 h j0 α) / scheduleScale h

theorem epochRate_pos {h : RateProfile} (hh : AdmissibleProfile h) (j : ℕ) : 0 < epochRate h j := by
  have := epochProfile_pos hh j
  have hn : (0 : ℝ) < dyadicTime j := by exact_mod_cast dyadicTime_pos j
  unfold epochRate
  positivity

theorem epochNoiseConstant_nonneg {h : RateProfile} (hh : AdmissibleProfile h) (hs : DyadicSummable h)
    {L R σ α : ℝ} (hL : 0 < L) (hR : 0 < R) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α < 1) :
    0 ≤ epochNoiseConstant h (firstActiveEpoch h L R σ) α := by
  have hc := epochConstants_proved h hh hs L R σ hL hR hσ α hα0 hα1
  have hlog : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((le_div_iff₀ hα0).mpr (by linarith))
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h1 := le_csSup hc.1 ⟨firstActiveEpoch h L R σ, le_rfl, rfl⟩
  have h2 := le_csSup hc.2.1 ⟨firstActiveEpoch h L R σ, le_rfl, rfl⟩
  have hk1 : 0 ≤ epochK1 h (firstActiveEpoch h L R σ) := (by positivity :
    0 ≤ ((24 * Real.log 2) * (firstActiveEpoch h L R σ : ℝ) + 18 * Real.log 2 + 6) /
      epochProfile h (firstActiveEpoch h L R σ) ^ 2).trans h1
  have hk2 : 0 ≤ epochK2 h (firstActiveEpoch h L R σ) α := (by positivity :
    0 ≤ 9 * Real.log (1 / α) / epochProfile h (firstActiveEpoch h L R σ) ^ 2).trans h2
  unfold epochNoiseConstant
  exact div_nonneg (add_nonneg hk1 hk2) (scheduleScale_pos h).le

theorem harmonic_epoch_bound {j r : ℕ} (hr : 0 < r) (hrN : r ≤ dyadicTime j) :
    harmonic r ≤ (j : ℝ) * Real.log 2 + 1 := by
  have hb : harmonic r ≤ 1 + Real.log r := by
    simpa only [harmonic, _root_.harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      Rat.cast_add, Rat.cast_one, Nat.cast_add, Nat.cast_one, one_div] using harmonic_le_one_add_log r
  have hl : Real.log (r : ℝ) ≤ Real.log (dyadicTime j : ℝ) :=
    Real.log_le_log (by exact_mod_cast hr) (by exact_mod_cast hrN)
  have he : Real.log (dyadicTime j : ℝ) = (j : ℝ) * Real.log 2 := by
    simp only [dyadicTime, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  linarith

theorem restartFailure_log {α : ℝ} (hα : 0 < α) (j : ℕ) :
    Real.log (1 / restartFailure α j) = 2 * ((j : ℝ) + 1) * Real.log 2 + Real.log (1 / α) := by
  unfold restartFailure
  rw [one_div_div, Real.log_div (by positivity) (ne_of_gt hα), Real.log_pow,
    Real.log_div (by norm_num) (ne_of_gt hα)]
  simp only [Real.log_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  ring

theorem epoch_noise_bound {h : RateProfile} (hh : AdmissibleProfile h) (hs : DyadicSummable h)
    {L R σ α : ℝ} (hL : 0 < L) (hR : 0 < R) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α < 1)
    {j r : ℕ} (hj : firstActiveEpoch h L R σ ≤ j) (hr : 0 < r) (hrN : r ≤ dyadicTime j) :
    6 * σ ^ 2 * epochStep h R σ j * harmonic r +
      9 * σ ^ 2 * epochStep h R σ j * Real.log (1 / restartFailure α j) ≤
        epochNoiseConstant h (firstActiveEpoch h L R σ) α * R * σ * epochRate h j := by
  have hc := epochConstants_proved h hh hs L R σ hL hR hσ α hα0 hα1
  have h1 := le_csSup hc.1 ⟨j, hj, rfl⟩
  have h2 := le_csSup hc.2.1 ⟨j, hj, rfl⟩
  have hp := epochProfile_pos hh j
  have hsc := scheduleScale_pos h
  have hn : (0 : ℝ) < dyadicTime j := by exact_mod_cast dyadicTime_pos j
  have hsn := Real.sqrt_pos.mpr hn
  have hb := harmonic_epoch_bound hr hrN
  have hγ := epochStep_pos hh hR hσ j
  have hcoeff : (6 * harmonic r + 9 * Real.log (1 / restartFailure α j)) /
      epochProfile h j ^ 2 ≤ epochK1 h (firstActiveEpoch h L R σ) +
        epochK2 h (firstActiveEpoch h L R σ) α := by
    rw [restartFailure_log hα0]
    apply le_trans _ (add_le_add h1 h2)
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    linarith
  have he : 6 * σ ^ 2 * epochStep h R σ j * harmonic r +
      9 * σ ^ 2 * epochStep h R σ j * Real.log (1 / restartFailure α j) =
      ((6 * harmonic r + 9 * Real.log (1 / restartFailure α j)) / epochProfile h j ^ 2) *
        (R * σ * epochRate h j / scheduleScale h) := by
    unfold epochStep epochRate
    field_simp
    <;> ring
  rw [he]
  have hm := mul_le_mul_of_nonneg_right hcoeff
    (show 0 ≤ R * σ * epochRate h j / scheduleScale h from
      div_nonneg (mul_nonneg (mul_nonneg hR.le hσ.le) (epochRate_pos hh j).le) hsc.le)
  apply hm.trans_eq
  unfold epochNoiseConstant
  ring

theorem epoch_distance_penalty {h : RateProfile} (hh : AdmissibleProfile h)
    {R σ α D : ℝ} (hR : 0 < R) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α < 1)
    {j r : ℕ} (hr : 0 < r) (hlate : dyadicTime j ≤ 2 * r)
    (hD : D ≤ (81 / 4 : ℝ) * R ^ 2 * Real.log (4 / α)) :
    4 * D / (epochStep h R σ j * (r : ℝ)) ≤
      162 * scheduleScale h * Real.log (4 / α) * R * σ * epochRate h j := by
  have hγ := epochStep_pos hh hR hσ j
  have hn : (0 : ℝ) < dyadicTime j := by exact_mod_cast dyadicTime_pos j
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hhalf : (dyadicTime j : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hlate
  have hlog : 0 ≤ Real.log (4 / α) := Real.log_nonneg ((le_div_iff₀ hα0).mpr (by linarith))
  have hbound : 4 * D / (epochStep h R σ j * (r : ℝ)) ≤
      162 * R ^ 2 * Real.log (4 / α) / ((dyadicTime j : ℝ) * epochStep h R σ j) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hm := mul_le_mul_of_nonneg_right hD (show 0 ≤ 4 * (dyadicTime j : ℝ) * epochStep h R σ j by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hhalf
      (show 0 ≤ 81 * R ^ 2 * Real.log (4 / α) * epochStep h R σ j by positivity)
    nlinarith
  apply hbound.trans_eq
  have hc := scheduleScale_pos h
  have hp := epochProfile_pos hh j
  have hsqrt := Real.sq_sqrt hn.le
  have hsn := Real.sqrt_pos.mpr hn
  unfold epochStep epochRate
  field_simp
  <;> nlinarith

def sufficiencyEvent {L R σ : ℝ} (P : ProblemInstance L R σ) (h : RateProfile) (α : ℝ) : Set P.Ω :=
  {ω | ∀ t, sqDistance (sgd P (dyadicSchedule h L R σ) t ω) P.xstar ≤
    (81 / 4 : ℝ) * R ^ 2 * Real.log (4 / α)} ∩
    ⋂ k, epochRestartEvent P h α (firstActiveEpoch h L R σ + k)

theorem sufficiencyEvent_measure {h : RateProfile} (hh : AdmissibleProfile h) (hs : DyadicSummable h)
    {L R σ α : ℝ} (hL : 0 < L) (hR : 0 < R) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α < 1)
    (P : ProblemInstance L R σ) : ENNReal.ofReal (1 - α) ≤ P.μ (sufficiencyEvent P h α) := by
  have hc := scheduleCalibration_proved h hh hs L R σ hL hR hσ
  have hg := globalRadius_proved L R σ hL hR hσ P (dyadicSchedule h L R σ)
    (dyadicSchedule_bounds hh hs hL hR hσ) hc.2.2.1 (α / 2) (by positivity) (by linarith)
  have hcal := dyadic_radius_calibration hh hs hL hR hσ hα0 hα1
  have hg' : ENNReal.ofReal (1 - α / 2) ≤ P.μ {ω | ∀ t,
      sqDistance (sgd P (dyadicSchedule h L R σ) t ω) P.xstar ≤
        (81 / 4 : ℝ) * R ^ 2 * Real.log (4 / α)} := hg.trans (measure_mono (fun ω hω t => (hω t).trans hcal))
  have he := all_epochRestartEvent_measure hh hs hL hR hσ hα0 hα1 P
  have hprob := measure_inter_lower (MeasurableSet.iInter fun k => epochRestartEvent_measurable P h α _) hg' he
  simpa only [sufficiencyEvent, show 1 - α / 2 + (1 - α / 2) - 1 = 1 - α by ring] using hprob

def WithinEpochStatement : Prop :=
  ∀ h : RateProfile, AdmissibleProfile h → DyadicSummable h →
    ∀ L R σ α : ℝ, 0 < L → 0 < R → 0 < σ → 0 < α → α < 1 →
    ∀ P : ProblemInstance.{uE, uΩ, uSeed} L R σ, ∀ ω ∈ sufficiencyEvent P h α,
    ∀ j : ℕ, firstActiveEpoch h L R σ ≤ j → ∀ r : ℕ, 0 < r → r ≤ dyadicTime j →
      (2 * r < dyadicTime j →
        P.objective.f (sgd P (dyadicSchedule h L R σ) (dyadicTime j + r) ω) -
          P.objective.f (sgd P (dyadicSchedule h L R σ) (dyadicTime j) ω) ≤
          epochNoiseConstant h (firstActiveEpoch h L R σ) α * R * σ * epochRate h j) ∧
      (dyadicTime j ≤ 2 * r → gap P (dyadicSchedule h L R σ) (dyadicTime j + r) ω ≤
        (162 * scheduleScale h * Real.log (4 / α) +
          epochNoiseConstant h (firstActiveEpoch h L R σ) α) * R * σ * epochRate h j)

theorem withinEpoch_proved : WithinEpochStatement := by
  intro h hh hs L R σ α hL hR hσ hα0 hα1 P ω hω j hj r hr hrN
  have hep := Set.mem_iInter.mp hω.2 (j - firstActiveEpoch h L R σ)
  rw [Nat.add_sub_of_le hj] at hep
  have hev := Set.mem_iInter.mp hep (⟨r - 1, by omega⟩ : Fin (dyadicTime j))
  have hsub : r - 1 + 1 = r := by omega
  simp only [restartEvent, Set.mem_setOf_eq, hsub] at hev
  have hn := epoch_noise_bound hh hs hL hR hσ hα0 hα1 hj hr hrN
  constructor
  · intro hearly
    simp only [epochComparator, if_pos hearly, sqDistance, sub_self, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero, zero_add] at hev
    exact hev.trans hn
  · intro hlate
    simp only [epochComparator, if_neg (not_lt_of_ge hlate)] at hev
    have hD := hω.1 (dyadicTime j)
    rw [sqDistance_comm] at hD
    have hd := epoch_distance_penalty hh hR hσ hα0 hα1 hr hlate hD
    dsimp only [gap]
    calc
      _ ≤ _ := hev
      _ = 4 * sqDistance P.xstar (sgd P (dyadicSchedule h L R σ) (dyadicTime j) ω) /
          (epochStep h R σ j * (r : ℝ)) +
          (6 * σ ^ 2 * epochStep h R σ j * harmonic r +
            9 * σ ^ 2 * epochStep h R σ j * Real.log (1 / restartFailure α j)) := by
        dsimp
        ring
      _ ≤ _ := add_le_add hd hn
      _ = _ := by ring

theorem optimizer_gradient_zero {L R σ : ℝ} (P : ProblemInstance L R σ) :
    gradient P.objective.f P.xstar = 0 := by
  have hm : IsLocalMin P.objective.f P.xstar := Filter.Eventually.of_forall P.minimizes
  simp only [gradient, hm.fderiv_eq_zero, map_zero]

theorem gap_le_distance {L R σ : ℝ} (hL : 0 ≤ L) (P : ProblemInstance L R σ)
    (η : Schedule) (n : ℕ) (ω : P.Ω) : gap P η n ω ≤ L * sqDistance (sgd P η n ω) P.xstar := by
  have hb := objective_smooth_upper P.objective hL P.xstar (sgd P η n ω)
  rw [optimizer_gradient_zero, inner_zero_left, add_zero] at hb
  unfold gap sqDistance
  linarith

end TimeUniformSGD
