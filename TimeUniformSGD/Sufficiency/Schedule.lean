import TimeUniformSGD.Basic.Profiles
import TimeUniformSGD.Basic.StepSums
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace TimeUniformSGD

set_option autoImplicit false

def MonotoneFromEpoch (h : RateProfile) (j : ℕ) : Prop :=
  ∀ m n : ℕ+, dyadicTime j ≤ (m : ℕ) → m ≤ n → h m ≤ h n

noncomputable def firstMonotoneEpoch (h : RateProfile) : ℕ :=
  sInf {j | 1 ≤ j ∧ MonotoneFromEpoch h j}

noncomputable def scheduleScale (h : RateProfile) : ℝ :=
  max 1 (Real.sqrt (∑' k : ℕ, 1 / (epochProfile h (firstMonotoneEpoch h + k)) ^ 2))

noncomputable def epochStep (h : RateProfile) (R σ : ℝ) (j : ℕ) : ℝ :=
  R / (σ * scheduleScale h * Real.sqrt (dyadicTime j : ℝ) * epochProfile h j)

noncomputable def firstActiveEpoch (h : RateProfile) (L R σ : ℝ) : ℕ :=
  sInf {j | firstMonotoneEpoch h ≤ j ∧ 1 ≤ epochProfile h j ∧ epochStep h R σ j ≤ 1 / (2 * L)}

/-- The full schedule contains no confidence parameter, instance, or path. -/
noncomputable def dyadicSchedule (h : RateProfile) (L R σ : ℝ) (t : ℕ) : ℝ :=
  if t < dyadicTime (firstActiveEpoch h L R σ) then 0
  else epochStep h R σ (Nat.log 2 t)

def ScheduleWellDefinedStatement : Prop :=
  ∀ h : RateProfile, AdmissibleProfile h → DyadicSummable h →
    ∀ L R σ : ℝ, 0 < L → 0 < R → 0 < σ →
      Set.Nonempty {j | 1 ≤ j ∧ MonotoneFromEpoch h j} ∧
      Set.Nonempty {j | firstMonotoneEpoch h ≤ j ∧ 1 ≤ epochProfile h j ∧
        epochStep h R σ j ≤ 1 / (2 * L)} ∧
      (∀ j t : ℕ, firstActiveEpoch h L R σ ≤ j →
        dyadicTime j ≤ t → t < dyadicTime (j + 1) →
        dyadicSchedule h L R σ t = epochStep h R σ j)

def ScheduleCalibrationStatement : Prop :=
  ∀ h : RateProfile, AdmissibleProfile h → DyadicSummable h →
    ∀ L R σ : ℝ, 0 < L → 0 < R → 0 < σ →
      (∀ j : ℕ, firstActiveEpoch h L R σ ≤ j →
        0 < epochStep h R σ j ∧ epochStep h R σ j ≤ 1 / (2 * L)) ∧
      (∀ i j : ℕ, firstActiveEpoch h L R σ ≤ i → i ≤ j →
        epochStep h R σ j ≤ epochStep h R σ i) ∧
      Summable (fun t : ℕ => (dyadicSchedule h L R σ t) ^ 2) ∧
      (∑' t : ℕ, (dyadicSchedule h L R σ t) ^ 2) =
        (∑' k : ℕ, (dyadicTime (firstActiveEpoch h L R σ + k) : ℝ) *
          (epochStep h R σ (firstActiveEpoch h L R σ + k)) ^ 2) ∧
      (∑' t : ℕ, (dyadicSchedule h L R σ t) ^ 2) ≤ R ^ 2 / σ ^ 2

open Filter

theorem epochProfile_pos {h : RateProfile} (hh : AdmissibleProfile h) (j : ℕ) :
    0 < epochProfile h j := hh.1 _

theorem epochProfile_summable {h : RateProfile} (hs : DyadicSummable h) :
    Summable (fun j => 1 / (epochProfile h j) ^ 2) := by
  apply (summable_nat_add_iff 1).mp
  exact hs

theorem firstMonotoneEpoch_exists {h : RateProfile} (hh : AdmissibleProfile h) :
    Set.Nonempty {j | 1 ≤ j ∧ MonotoneFromEpoch h j} := by
  obtain ⟨n0, hn0⟩ := hh.2.1
  refine ⟨(n0 : ℕ), n0.pos, ?_⟩
  intro m n hm hmn
  apply hn0 m n _ hmn
  change (n0 : ℕ) ≤ (m : ℕ)
  exact (Nat.lt_two_pow_self (n := (n0 : ℕ))).le.trans hm

theorem firstMonotoneEpoch_spec {h : RateProfile} (hh : AdmissibleProfile h) :
    1 ≤ firstMonotoneEpoch h ∧ MonotoneFromEpoch h (firstMonotoneEpoch h) :=
  Nat.sInf_mem (firstMonotoneEpoch_exists hh)

theorem epochProfile_mono {h : RateProfile} (hh : AdmissibleProfile h)
    {i j : ℕ} (hi : firstMonotoneEpoch h ≤ i) (hij : i ≤ j) :
    epochProfile h i ≤ epochProfile h j := by
  apply (firstMonotoneEpoch_spec hh).2
  · exact dyadicTime_mono hi
  · exact dyadicTime_mono hij

theorem scheduleScale_ge_one (h : RateProfile) : 1 ≤ scheduleScale h := le_max_left _ _

theorem scheduleScale_pos (h : RateProfile) : 0 < scheduleScale h :=
  lt_of_lt_of_le zero_lt_one (scheduleScale_ge_one h)

theorem epochProfile_tendsto_atTop {h : RateProfile} (hh : AdmissibleProfile h)
    (hs : DyadicSummable h) : Tendsto (epochProfile h) atTop atTop := by
  have ht := (epochProfile_summable hs).tendsto_atTop_zero
  apply tendsto_atTop.mpr
  intro B
  let K := max B 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have he := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / K ^ 2 by positivity))
  filter_upwards [he] with j hj
  have hp := epochProfile_pos hh j
  have hlt : K < epochProfile h j := by
    by_contra hn
    have hle : epochProfile h j ≤ K := le_of_not_gt hn
    have hsq : (epochProfile h j) ^ 2 ≤ K ^ 2 := by nlinarith
    have hinv := one_div_le_one_div_of_le (sq_pos_of_pos hp) hsq
    exact (not_lt_of_ge hinv) hj
  exact (le_max_left B 1).trans hlt.le

theorem epochStep_pos {h : RateProfile} (hh : AdmissibleProfile h) {R σ : ℝ}
    (hR : 0 < R) (hσ : 0 < σ) (j : ℕ) : 0 < epochStep h R σ j := by
  have hc := scheduleScale_pos h
  have hp := epochProfile_pos hh j
  have hn : (0 : ℝ) < dyadicTime j := by exact_mod_cast dyadicTime_pos j
  unfold epochStep
  positivity

theorem firstActiveEpoch_exists {h : RateProfile} (hh : AdmissibleProfile h)
    (hs : DyadicSummable h) {L R σ : ℝ} (hL : 0 < L) (hR : 0 < R) (hσ : 0 < σ) :
    Set.Nonempty {j | firstMonotoneEpoch h ≤ j ∧ 1 ≤ epochProfile h j ∧
      epochStep h R σ j ≤ 1 / (2 * L)} := by
  have he := (epochProfile_tendsto_atTop hh hs).eventually_ge_atTop
    (max 1 (2 * L * R / σ))
  obtain ⟨j, hj, hp⟩ := (eventually_ge_atTop (firstMonotoneEpoch h) |>.and he).exists
  refine ⟨j, hj, (le_max_left _ _).trans hp, ?_⟩
  have hp0 := epochProfile_pos hh j
  have hc := scheduleScale_ge_one h
  have hc0 := scheduleScale_pos h
  have hn : (1 : ℝ) ≤ dyadicTime j := by exact_mod_cast dyadicTime_pos j
  have hsqrt : 1 ≤ Real.sqrt (dyadicTime j : ℝ) := by
    simpa using Real.sqrt_le_sqrt hn
  have ht : 2 * L * R ≤ σ * epochProfile h j := by
    simpa only [mul_comm] using (div_le_iff₀ hσ).mp ((le_max_right _ _).trans hp)
  have hden : 2 * L * R ≤ σ * scheduleScale h * Real.sqrt (dyadicTime j : ℝ) *
      epochProfile h j := by
    have h1 : σ ≤ σ * scheduleScale h := by nlinarith
    have h2 : σ * scheduleScale h ≤ σ * scheduleScale h * Real.sqrt (dyadicTime j : ℝ) := by
      nlinarith
    nlinarith
  unfold epochStep
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

theorem firstActiveEpoch_spec {h : RateProfile} (hh : AdmissibleProfile h)
    (hs : DyadicSummable h) {L R σ : ℝ} (hL : 0 < L) (hR : 0 < R) (hσ : 0 < σ) :
    firstMonotoneEpoch h ≤ firstActiveEpoch h L R σ ∧
      1 ≤ epochProfile h (firstActiveEpoch h L R σ) ∧
      epochStep h R σ (firstActiveEpoch h L R σ) ≤ 1 / (2 * L) :=
  Nat.sInf_mem (firstActiveEpoch_exists hh hs hL hR hσ)

theorem dyadicSchedule_on_epoch {h : RateProfile} {L R σ : ℝ} {j t : ℕ}
    (hj : firstActiveEpoch h L R σ ≤ j) (ht : dyadicTime j ≤ t)
    (ht' : t < dyadicTime (j + 1)) : dyadicSchedule h L R σ t = epochStep h R σ j := by
  have hstart : dyadicTime (firstActiveEpoch h L R σ) ≤ t := (dyadicTime_mono hj).trans ht
  simp only [dyadicSchedule, if_neg (not_lt_of_ge hstart)]
  rw [Nat.log_eq_of_pow_le_of_lt_pow ht ht']

theorem scheduleWellDefined_proved : ScheduleWellDefinedStatement := by
  intro h hh hs L R σ hL hR hσ
  exact ⟨firstMonotoneEpoch_exists hh, firstActiveEpoch_exists hh hs hL hR hσ,
    fun j t hj ht ht' => dyadicSchedule_on_epoch hj ht ht'⟩

theorem epochStep_antitone {h : RateProfile} (hh : AdmissibleProfile h)
    {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) {i j : ℕ}
    (hi : firstMonotoneEpoch h ≤ i) (hij : i ≤ j) : epochStep h R σ j ≤ epochStep h R σ i := by
  have hc := scheduleScale_pos h
  have hpi := epochProfile_pos hh i
  have hpj := epochProfile_pos hh j
  have hni : (0 : ℝ) < dyadicTime i := by exact_mod_cast dyadicTime_pos i
  have hnj : (0 : ℝ) < dyadicTime j := by exact_mod_cast dyadicTime_pos j
  have hn : Real.sqrt (dyadicTime i : ℝ) ≤ Real.sqrt (dyadicTime j : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast dyadicTime_mono hij)
  have hp := epochProfile_mono hh hi hij
  unfold epochStep
  apply div_le_div_of_nonneg_left hR.le (by positivity)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hn (by positivity)) hp (by positivity) (by positivity)

theorem active_epochStep_bounds {h : RateProfile} (hh : AdmissibleProfile h)
    (hs : DyadicSummable h) {L R σ : ℝ} (hL : 0 < L) (hR : 0 < R) (hσ : 0 < σ)
    {j : ℕ} (hj : firstActiveEpoch h L R σ ≤ j) :
    0 < epochStep h R σ j ∧ epochStep h R σ j ≤ 1 / (2 * L) := by
  have hs0 := firstActiveEpoch_spec hh hs hL hR hσ
  exact ⟨epochStep_pos hh hR hσ j, (epochStep_antitone hh hR hσ hs0.1 hj).trans hs0.2.2⟩

theorem dyadicSchedule_bounds {h : RateProfile} (hh : AdmissibleProfile h)
    (hs : DyadicSummable h) {L R σ : ℝ} (hL : 0 < L) (hR : 0 < R) (hσ : 0 < σ) (t : ℕ) :
    0 ≤ dyadicSchedule h L R σ t ∧ dyadicSchedule h L R σ t ≤ 1 / (2 * L) := by
  unfold dyadicSchedule
  split_ifs with ht
  · exact ⟨le_rfl, by positivity⟩
  · have hj : firstActiveEpoch h L R σ ≤ Nat.log 2 t :=
      Nat.le_log_of_pow_le (by decide) (le_of_not_gt ht)
    exact ⟨(active_epochStep_bounds hh hs hL hR hσ hj).1.le,
      (active_epochStep_bounds hh hs hL hR hσ hj).2⟩

theorem epochStep_energy {h : RateProfile} (hh : AdmissibleProfile h) {R σ : ℝ}
    (hσ : 0 < σ) (j : ℕ) :
    (dyadicTime j : ℝ) * (epochStep h R σ j) ^ 2 =
      (R ^ 2 / (σ ^ 2 * scheduleScale h ^ 2)) * (1 / epochProfile h j ^ 2) := by
  have hc := scheduleScale_pos h
  have hp := epochProfile_pos hh j
  have hn : (0 : ℝ) < dyadicTime j := by exact_mod_cast dyadicTime_pos j
  have hsqrt : Real.sqrt (dyadicTime j : ℝ) ^ 2 = dyadicTime j := Real.sq_sqrt hn.le
  unfold epochStep
  rw [div_pow, mul_pow, mul_pow, mul_pow, hsqrt]
  field_simp

theorem epoch_energy_summable {h : RateProfile} (hh : AdmissibleProfile h) (hs : DyadicSummable h)
    {R σ : ℝ} (hσ : 0 < σ) (j0 : ℕ) :
    Summable (fun k => (dyadicTime (j0 + k) : ℝ) * epochStep h R σ (j0 + k) ^ 2) := by
  simp_rw [epochStep_energy hh hσ]
  apply Summable.mul_left
  have ht := (summable_nat_add_iff j0).mpr (epochProfile_summable hs)
  simpa only [Nat.add_comm] using ht

theorem dyadicSchedule_energy_prefix (h : RateProfile) (L R σ : ℝ) (n : ℕ) :
    (∑ t ∈ Finset.range (dyadicTime (firstActiveEpoch h L R σ + n)),
      dyadicSchedule h L R σ t ^ 2) =
        ∑ k ∈ Finset.range n, (dyadicTime (firstActiveEpoch h L R σ + k) : ℝ) *
          epochStep h R σ (firstActiveEpoch h L R σ + k) ^ 2 := by
  let j0 := firstActiveEpoch h L R σ
  change (∑ t ∈ Finset.range (dyadicTime (j0 + n)), dyadicSchedule h L R σ t ^ 2) =
    ∑ k ∈ Finset.range n, (dyadicTime (j0 + k) : ℝ) * epochStep h R σ (j0 + k) ^ 2
  induction n with
  | zero =>
    simp only [Nat.add_zero, Finset.range_zero, Finset.sum_empty]
    apply Finset.sum_eq_zero
    intro t ht
    have hlt : t < dyadicTime (firstActiveEpoch h L R σ) := Finset.mem_range.mp ht
    simp only [dyadicSchedule, if_pos hlt, zero_pow (by decide : 2 ≠ 0)]
  | succ n ih =>
    rw [show j0 + (n + 1) = (j0 + n) + 1 by omega, dyadicTime_succ]
    rw [show 2 * dyadicTime (j0 + n) = dyadicTime (j0 + n) + dyadicTime (j0 + n) by omega]
    rw [Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    calc
      _ = ∑ t ∈ Finset.range (dyadicTime (j0 + n)), epochStep h R σ (j0 + n) ^ 2 := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [dyadicSchedule_on_epoch (j := j0 + n) (by change j0 ≤ j0 + n; omega) (by omega) (by
          rw [dyadicTime_succ]
          have := Finset.mem_range.mp ht
          omega)]
      _ = _ := by simp

theorem dyadicSchedule_energy_sum {h : RateProfile} (hh : AdmissibleProfile h) (hs : DyadicSummable h)
    (L R : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun t => dyadicSchedule h L R σ t ^ 2) ∧
      (∑' t, dyadicSchedule h L R σ t ^ 2) =
        ∑' k, (dyadicTime (firstActiveEpoch h L R σ + k) : ℝ) *
          epochStep h R σ (firstActiveEpoch h L R σ + k) ^ 2 := by
  let j0 := firstActiveEpoch h L R σ
  let e := fun k => (dyadicTime (j0 + k) : ℝ) * epochStep h R σ (j0 + k) ^ 2
  have he : Summable e := epoch_energy_summable hh hs hσ j0
  have hb (n : ℕ) : (∑ t ∈ Finset.range n, dyadicSchedule h L R σ t ^ 2) ≤ ∑' k, e k := by
    calc
      _ ≤ ∑ t ∈ Finset.range (dyadicTime (j0 + n)), dyadicSchedule h L R σ t ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · apply Finset.range_mono
          exact (Nat.lt_two_pow_self (n := n)).le.trans (dyadicTime_mono (by omega))
        · intro t ht ht'
          positivity
      _ = ∑ k ∈ Finset.range n, e k := dyadicSchedule_energy_prefix h L R σ n
      _ ≤ ∑' k, e k := he.sum_le_tsum _ (fun k hk => by dsimp only [e]; positivity)
  have hsum : Summable (fun t => dyadicSchedule h L R σ t ^ 2) :=
    summable_of_sum_range_le (fun t => sq_nonneg _) hb
  refine ⟨hsum, ?_⟩
  have ht : Tendsto (fun n => dyadicTime (j0 + n)) atTop atTop := by
    apply tendsto_atTop_mono (fun n => (Nat.lt_two_pow_self (n := n)).le.trans
      (dyadicTime_mono (by omega))) tendsto_id
  have htime := hsum.hasSum.tendsto_sum_nat.comp ht
  have hep := he.hasSum.tendsto_sum_nat
  have heq : (fun n => ∑ t ∈ Finset.range (dyadicTime (j0 + n)), dyadicSchedule h L R σ t ^ 2) =
      (fun n => ∑ k ∈ Finset.range n, e k) := funext (dyadicSchedule_energy_prefix h L R σ)
  simp only [Function.comp_def] at htime
  rw [heq] at htime
  exact tendsto_nhds_unique htime hep

theorem scheduleScale_sq_ge_tail (h : RateProfile) :
    (∑' k : ℕ, 1 / epochProfile h (firstMonotoneEpoch h + k) ^ 2) ≤ scheduleScale h ^ 2 := by
  have ht : 0 ≤ ∑' k : ℕ, 1 / epochProfile h (firstMonotoneEpoch h + k) ^ 2 :=
    tsum_nonneg (fun k => by positivity)
  have hle : Real.sqrt (∑' k : ℕ, 1 / epochProfile h (firstMonotoneEpoch h + k) ^ 2) ≤
      scheduleScale h := le_max_right _ _
  have hs := Real.sq_sqrt ht
  have hc := scheduleScale_pos h
  nlinarith [Real.sqrt_nonneg (∑' k : ℕ, 1 / epochProfile h (firstMonotoneEpoch h + k) ^ 2)]

theorem schedule_energy_le {h : RateProfile} (hh : AdmissibleProfile h) (hs : DyadicSummable h)
    {L R σ : ℝ} (hL : 0 < L) (hR : 0 < R) (hσ : 0 < σ) :
    (∑' t, dyadicSchedule h L R σ t ^ 2) ≤ R ^ 2 / σ ^ 2 := by
  let j0 := firstActiveEpoch h L R σ
  let J := firstMonotoneEpoch h
  have hj := (firstActiveEpoch_spec hh hs hL hR hσ).1
  have hsj : Summable (fun k => 1 / epochProfile h (j0 + k) ^ 2) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff j0).mpr (epochProfile_summable hs)
  have hsJ : Summable (fun k => 1 / epochProfile h (J + k) ^ 2) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff J).mpr (epochProfile_summable hs)
  have htail : (∑' k, 1 / epochProfile h (j0 + k) ^ 2) ≤ scheduleScale h ^ 2 := by
    apply le_trans (hsj.tsum_le_tsum _ hsJ) (scheduleScale_sq_ge_tail h)
    intro k
    have hp := epochProfile_pos hh (J + k)
    have hm := epochProfile_mono hh (i := J + k) (j := j0 + k) (by dsimp only [J]; omega)
      (by change J ≤ j0 at hj; omega)
    apply one_div_le_one_div_of_le (sq_pos_of_pos hp)
    nlinarith
  rw [(dyadicSchedule_energy_sum hh hs L R hσ).2]
  simp_rw [epochStep_energy hh hσ]
  rw [tsum_mul_left]
  have hc := scheduleScale_pos h
  calc
    _ ≤ (R ^ 2 / (σ ^ 2 * scheduleScale h ^ 2)) * scheduleScale h ^ 2 :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = R ^ 2 / σ ^ 2 := by field_simp

theorem scheduleCalibration_proved : ScheduleCalibrationStatement := by
  intro h hh hs L R σ hL hR hσ
  have hspec := firstActiveEpoch_spec hh hs hL hR hσ
  exact ⟨fun j hj => active_epochStep_bounds hh hs hL hR hσ hj,
    fun i j hi hij => epochStep_antitone hh hR hσ (hspec.1.trans hi) hij,
    (dyadicSchedule_energy_sum hh hs L R hσ).1,
    (dyadicSchedule_energy_sum hh hs L R hσ).2, schedule_energy_le hh hs hL hR hσ⟩

end TimeUniformSGD
