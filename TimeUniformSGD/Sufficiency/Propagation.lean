import TimeUniformSGD.Sufficiency.WithinEpoch

namespace TimeUniformSGD
set_option autoImplicit false
universe uE uΩ uSeed

noncomputable def latterConstant (h : RateProfile) (L R σ α : ℝ) : ℝ :=
  (324 * scheduleScale h * Real.log (4 / α) + (2 + Real.sqrt 2) *
    epochNoiseConstant h (firstActiveEpoch h L R σ) α) * R * σ

noncomputable def prefixCut (h : RateProfile) (L R σ : ℝ) : ℕ :=
  3 * dyadicTime (firstActiveEpoch h L R σ) / 2

theorem active_epoch_ge_one {h : RateProfile} (hh : AdmissibleProfile h) (hs : DyadicSummable h)
    {L R σ : ℝ} (hL : 0 < L) (hR : 0 < R) (hσ : 0 < σ) :
    1 ≤ firstActiveEpoch h L R σ :=
  (firstMonotoneEpoch_spec hh).1.trans (firstActiveEpoch_spec hh hs hL hR hσ).1

theorem dyadicTime_pred {j : ℕ} (hj : 1 ≤ j) : dyadicTime j = 2 * dyadicTime (j - 1) := by
  conv_lhs => rw [show j = (j - 1) + 1 by omega]
  exact dyadicTime_succ _

theorem prefixCut_properties {h : RateProfile} (hh : AdmissibleProfile h) (hs : DyadicSummable h)
    {L R σ : ℝ} (hL : 0 < L) (hR : 0 < R) (hσ : 0 < σ) :
    1 < prefixCut h L R σ ∧
    2 * prefixCut h L R σ = 3 * dyadicTime (firstActiveEpoch h L R σ) ∧
    dyadicTime (firstActiveEpoch h L R σ) < prefixCut h L R σ := by
  have he := dyadicTime_pred (active_epoch_ge_one hh hs hL hR hσ)
  have hp := dyadicTime_pos (firstActiveEpoch h L R σ - 1)
  unfold prefixCut
  omega

theorem rate_double_compare {h : RateProfile} (hh : AdmissibleProfile h) {j : ℕ} {n : ℕ+}
    (hj : firstMonotoneEpoch h ≤ j) (hlo : dyadicTime j ≤ (n : ℕ))
    (hhi : (n : ℕ) ≤ 2 * dyadicTime j) :
    epochRate h j ≤ Real.sqrt 2 * rateEnvelope h n := by
  have hN : (0 : ℝ) < dyadicTime j := by exact_mod_cast dyadicTime_pos j
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hm : epochProfile h j ≤ h n := (firstMonotoneEpoch_spec hh).2 _ _
    (dyadicTime_mono hj) hlo
  have ht : Real.sqrt (n : ℝ) ≤ Real.sqrt 2 * Real.sqrt (dyadicTime j : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    exact_mod_cast hhi
  unfold epochRate rateEnvelope
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hN) (Real.sqrt_pos.mpr hn)).mpr
  calc
    _ ≤ epochProfile h j * (Real.sqrt 2 * Real.sqrt (dyadicTime j : ℝ)) :=
      mul_le_mul_of_nonneg_left ht (epochProfile_pos hh j).le
    _ ≤ h n * (Real.sqrt 2 * Real.sqrt (dyadicTime j : ℝ)) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by ring

theorem epochRate_pred_le {h : RateProfile} (hh : AdmissibleProfile h) {j : ℕ}
    (hj : firstMonotoneEpoch h ≤ j - 1) (hj1 : 1 ≤ j) :
    epochRate h (j - 1) ≤ Real.sqrt 2 * epochRate h j := by
  exact rate_double_compare hh hj (dyadicTime_mono (by omega)) (by
    change dyadicTime j ≤ 2 * dyadicTime (j - 1)
    rw [dyadicTime_pred hj1])

/-- Endpoints belong to the preceding epoch: the terminal offset is always in `1,...,N_j`. -/
theorem terminal_epoch_decomposition {j0 t : ℕ} (hj0 : 1 ≤ j0)
    (ht : 3 * dyadicTime j0 / 2 ≤ t) :
    ∃ j r : ℕ, j0 ≤ j ∧ 0 < r ∧ r ≤ dyadicTime j ∧ t = dyadicTime j + r ∧
      (2 * r < dyadicTime j → j0 < j) := by
  have he := dyadicTime_pred hj0
  have hp := dyadicTime_pos (j0 - 1)
  have htN : dyadicTime j0 < t := by omega
  have ht1 : 0 < t - 1 := by omega
  let j := Nat.log 2 (t - 1)
  have hlo : dyadicTime j ≤ t - 1 := Nat.pow_log_le_self 2 (by omega)
  have hhi : t - 1 < dyadicTime (j + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hj : j0 ≤ j := Nat.le_log_of_pow_le (by decide) (show dyadicTime j0 ≤ t - 1 by omega)
  rw [dyadicTime_succ] at hhi
  refine ⟨j, t - dyadicTime j, hj, by omega, by omega, by omega, ?_⟩
  intro hr
  by_contra hn
  have hjEq : j = j0 := by omega
  rw [hjEq] at hr
  omega

def EpochPropagationStatement : Prop :=
  ∀ h : RateProfile, AdmissibleProfile h → DyadicSummable h →
    ∀ L R σ α : ℝ, 0 < L → 0 < R → 0 < σ → 0 < α → α < 1 →
    ∀ P : ProblemInstance.{uE, uΩ, uSeed} L R σ, ∀ ω ∈ sufficiencyEvent P h α,
    ∀ t : ℕ+, prefixCut h L R σ ≤ (t : ℕ) →
      gap P (dyadicSchedule h L R σ) t ω ≤ latterConstant h L R σ α * rateEnvelope h t

theorem epochPropagation_proved : EpochPropagationStatement := by
  intro h hh hs L R σ α hL hR hσ hα0 hα1 P ω hω t ht
  let j0 := firstActiveEpoch h L R σ
  let A := 162 * scheduleScale h * Real.log (4 / α)
  let B := epochNoiseConstant h j0 α
  have hsc := scheduleScale_pos h
  have hlog : 0 ≤ Real.log (4 / α) := Real.log_nonneg ((le_div_iff₀ hα0).mpr (by linarith))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := epochNoiseConstant_nonneg hh hs hL hR hσ hα0 hα1
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs20 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs21 : 1 ≤ Real.sqrt 2 := by nlinarith
  obtain ⟨j, r, hj, hr, hrN, htr, hearly⟩ := terminal_epoch_decomposition
    (active_epoch_ge_one hh hs hL hR hσ) ht
  have hw := withinEpoch_proved h hh hs L R σ α hL hR hσ hα0 hα1 P ω hω j hj r hr hrN
  have hepoch : gap P (dyadicSchedule h L R σ) (dyadicTime j + r) ω ≤
      (Real.sqrt 2 * A + (Real.sqrt 2 + 1) * B) * R * σ * epochRate h j := by
    by_cases he : 2 * r < dyadicTime j
    · have hj' : j0 ≤ j - 1 := by have := hearly he; dsimp only [j0]; omega
      have hj1 : 1 ≤ j := (active_epoch_ge_one hh hs hL hR hσ).trans hj
      have hend := (withinEpoch_proved h hh hs L R σ α hL hR hσ hα0 hα1 P ω hω
        (j - 1) hj' (dyadicTime (j - 1)) (dyadicTime_pos _) le_rfl).2 (by omega)
      have hN : dyadicTime (j - 1) + dyadicTime (j - 1) = dyadicTime j := by
        rw [dyadicTime_pred hj1]; omega
      rw [hN] at hend
      have hrate := epochRate_pred_le hh ((firstActiveEpoch_spec hh hs hL hR hσ).1.trans hj') hj1
      have hm := mul_le_mul_of_nonneg_left hrate
        (show 0 ≤ (A + B) * R * σ by positivity)
      have hinc := hw.1 he
      dsimp only [gap] at hend ⊢
      change _ ≤ (A + B) * R * σ * epochRate h (j - 1) at hend
      change _ ≤ B * R * σ * epochRate h j at hinc
      nlinarith only [hend, hm, hinc]
    · have hb := hw.2 (by omega)
      change _ ≤ (A + B) * R * σ * epochRate h j at hb
      apply hb.trans
      have hc : A + B ≤ Real.sqrt 2 * A + (Real.sqrt 2 + 1) * B := by nlinarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc hR.le) hσ.le) (epochRate_pos hh j).le
  have hrate := rate_double_compare hh ((firstActiveEpoch_spec hh hs hL hR hσ).1.trans hj)
    (n := t) (by omega) (by omega)
  have hm := mul_le_mul_of_nonneg_left hrate
    (show 0 ≤ (Real.sqrt 2 * A + (Real.sqrt 2 + 1) * B) * R * σ by positivity)
  rw [htr]
  apply hepoch.trans
  apply hm.trans_eq
  unfold latterConstant
  dsimp only [A, B, j0] at *
  ring_nf
  rw [hs2]
  ring

end TimeUniformSGD
