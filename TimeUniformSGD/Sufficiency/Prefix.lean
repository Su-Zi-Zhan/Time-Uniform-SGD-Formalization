import TimeUniformSGD.Sufficiency.Propagation
import Mathlib.Order.ConditionallyCompleteLattice.Finset

namespace TimeUniformSGD
set_option autoImplicit false
universe uE uΩ uSeed

noncomputable def prefixTimes (h : RateProfile) (L R σ : ℝ) : Finset ℕ+ :=
  (Finset.range (prefixCut h L R σ - 1)).image (fun k => (⟨k + 1, by omega⟩ : ℕ+))

noncomputable def prefixMinimum (h : RateProfile) (L R σ : ℝ) : ℝ :=
  sInf (cappedRate h '' (prefixTimes h L R σ : Set ℕ+))

noncomputable def prefixConstant (h : RateProfile) (L R σ α : ℝ) : ℝ :=
  (L * R ^ 2 / 2 + epochNoiseConstant h (firstActiveEpoch h L R σ) α * R * σ *
    epochRate h (firstActiveEpoch h L R σ)) / prefixMinimum h L R σ

theorem mem_prefixTimes {h : RateProfile} {L R σ : ℝ} {n : ℕ+} :
    n ∈ prefixTimes h L R σ ↔ (n : ℕ) < prefixCut h L R σ := by
  classical
  simp only [prefixTimes, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    change k + 1 < _
    omega
  · intro hn
    refine ⟨(n : ℕ) - 1, by have := n.pos; omega, ?_⟩
    apply Subtype.ext
    exact Nat.sub_add_cancel n.pos

theorem cappedRate_pos {h : RateProfile} (hh : AdmissibleProfile h) (n : ℕ+) : 0 < cappedRate h n := by
  have hp := hh.1 n
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  unfold cappedRate rateEnvelope
  positivity

theorem prefixMinimum_properties {h : RateProfile} (hh : AdmissibleProfile h) (hs : DyadicSummable h)
    {L R σ : ℝ} (hL : 0 < L) (hR : 0 < R) (hσ : 0 < σ) :
    0 < prefixMinimum h L R σ ∧
      ∀ n : ℕ+, (n : ℕ) < prefixCut h L R σ → prefixMinimum h L R σ ≤ cappedRate h n := by
  let S := cappedRate h '' (prefixTimes h L R σ : Set ℕ+)
  have hfin : S.Finite := (prefixTimes h L R σ).finite_toSet.image _
  have hne : S.Nonempty := ⟨cappedRate h 1, 1,
    mem_prefixTimes.mpr (prefixCut_properties hh hs hL hR hσ).1, rfl⟩
  have hpos : 0 < sInf S := (hfin.lt_csInf_iff hne).mpr (by
    rintro v ⟨n, hn, rfl⟩
    exact cappedRate_pos hh n)
  exact ⟨hpos, fun n hn => csInf_le hfin.bddBelow ⟨n, mem_prefixTimes.mpr hn, rfl⟩⟩

theorem sgd_frozen_prefix {L R σ : ℝ} (P : ProblemInstance L R σ) (h : RateProfile)
    {t : ℕ} (ht : t ≤ dyadicTime (firstActiveEpoch h L R σ)) (ω : P.Ω) :
    sgd P (dyadicSchedule h L R σ) t ω = P.x0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sgd, show dyadicSchedule h L R σ t = 0 by
      simp only [dyadicSchedule, if_pos (show t < dyadicTime (firstActiveEpoch h L R σ) by omega)]]
    simpa using ih (by omega)

theorem frozen_gap_bound {L R σ : ℝ} (hL : 0 < L) (hR : 0 < R)
    (P : ProblemInstance L R σ) (h : RateProfile) {t : ℕ}
    (ht : t ≤ dyadicTime (firstActiveEpoch h L R σ)) (ω : P.Ω) :
    gap P (dyadicSchedule h L R σ) t ω ≤ L * R ^ 2 / 2 := by
  have hb := gap_le_distance hL.le P (dyadicSchedule h L R σ) t ω
  rw [sgd_frozen_prefix P h ht ω] at hb
  have hd := P.initial_distance
  have hsq : ‖P.x0 - P.xstar‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (P.x0 - P.xstar)]
  have hm := mul_le_mul_of_nonneg_left hsq hL.le
  unfold sqDistance at hb
  linarith

/-- Only early restarts in the first active epoch are needed for prefix absorption.
The radius event in the manuscript may therefore be omitted from this local lemma. -/
def prefixRestartEvent {L R σ : ℝ} (P : ProblemInstance L R σ) (h : RateProfile) (α : ℝ) : Set P.Ω :=
  {ω | ∀ r : ℕ+, 2 * (r : ℕ) < dyadicTime (firstActiveEpoch h L R σ) →
    ω ∈ restartEvent P (dyadicSchedule h L R σ) (dyadicTime (firstActiveEpoch h L R σ)) r
      (epochStep h R σ (firstActiveEpoch h L R σ)) (restartFailure α (firstActiveEpoch h L R σ))
      (sgd P (dyadicSchedule h L R σ) (dyadicTime (firstActiveEpoch h L R σ)))}

theorem sufficiencyEvent_subset_prefix {L R σ α : ℝ} (P : ProblemInstance L R σ) (h : RateProfile) :
    sufficiencyEvent P h α ⊆ prefixRestartEvent P h α := by
  intro ω hω r hr
  have he := Set.mem_iInter.mp hω.2 0
  simp only [Nat.add_zero] at he
  have hv := Set.mem_iInter.mp he (⟨(r : ℕ) - 1, by have := r.pos; omega⟩ :
    Fin (dyadicTime (firstActiveEpoch h L R σ)))
  simp only [Nat.sub_add_cancel r.pos, epochComparator, if_pos hr,
    restartEvent, Set.mem_setOf_eq] at hv
  convert hv using 1 <;> rfl

def PrefixAbsorptionStatement : Prop :=
  ∀ h : RateProfile, AdmissibleProfile h → DyadicSummable h →
    ∀ L R σ α : ℝ, 0 < L → 0 < R → 0 < σ → 0 < α → α < 1 →
      0 < prefixMinimum h L R σ ∧
      ∀ P : ProblemInstance.{uE, uΩ, uSeed} L R σ, ∀ ω ∈ prefixRestartEvent P h α,
      ∀ t : ℕ+, (t : ℕ) < prefixCut h L R σ →
        gap P (dyadicSchedule h L R σ) t ω ≤ prefixConstant h L R σ α * cappedRate h t

theorem prefixAbsorption_proved : PrefixAbsorptionStatement := by
  intro h hh hs L R σ α hL hR hσ hα0 hα1
  have hm := prefixMinimum_properties hh hs hL hR hσ
  refine ⟨hm.1, ?_⟩
  intro P ω hω t ht
  let j0 := firstActiveEpoch h L R σ
  let B := epochNoiseConstant h j0 α * R * σ * epochRate h j0
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (mul_nonneg
    (epochNoiseConstant_nonneg hh hs hL hR hσ hα0 hα1) hR.le) hσ.le) (epochRate_pos hh j0).le
  have hb : gap P (dyadicSchedule h L R σ) t ω ≤ L * R ^ 2 / 2 + B := by
    by_cases htN : (t : ℕ) ≤ dyadicTime j0
    · exact (frozen_gap_bound hL hR P h htN ω).trans (le_add_of_nonneg_right hB)
    · let r := (t : ℕ) - dyadicTime j0
      have hr : 0 < r := by dsimp only [r]; omega
      have hcut := (prefixCut_properties hh hs hL hR hσ).2.1
      have hearly : 2 * r < dyadicTime j0 := by dsimp only [j0, r] at *; omega
      have hrN : r ≤ dyadicTime j0 := by omega
      have hev := hω (⟨r, hr⟩ : ℕ+) hearly
      simp only [restartEvent, Set.mem_setOf_eq, sqDistance, sub_self, norm_zero,
        zero_pow (by decide : 2 ≠ 0), zero_div, mul_zero, zero_add] at hev
      have hw := hev.trans (epoch_noise_bound hh hs hL hR hσ hα0 hα1 (j := j0) le_rfl hr hrN)
      have hbase := frozen_gap_bound hL hR P h (t := dyadicTime j0) le_rfl ω
      have he : dyadicTime j0 + r = (t : ℕ) := by dsimp only [r]; omega
      change P.objective.f (sgd P (dyadicSchedule h L R σ) (dyadicTime j0 + r) ω) -
        P.objective.f (sgd P (dyadicSchedule h L R σ) (dyadicTime j0) ω) ≤ B at hw
      rw [he] at hw
      unfold gap at hbase ⊢
      linarith
  apply hb.trans
  have htop : 0 ≤ L * R ^ 2 / 2 + B := by positivity
  have hratio : 1 ≤ cappedRate h t / prefixMinimum h L R σ := (le_div_iff₀ hm.1).mpr (by
    simpa only [one_mul] using hm.2 t ht)
  have hmul := mul_le_mul_of_nonneg_left hratio htop
  calc
    _ = (L * R ^ 2 / 2 + B) * 1 := by ring
    _ ≤ _ := hmul
    _ = _ := by dsimp only [prefixConstant, B, j0]; ring

end TimeUniformSGD
