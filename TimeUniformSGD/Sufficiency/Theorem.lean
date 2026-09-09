import TimeUniformSGD.Probability.Coverage
import TimeUniformSGD.Sufficiency.EpochBounds
import TimeUniformSGD.Sufficiency.Prefix

namespace TimeUniformSGD

set_option autoImplicit false

universe uE uΩ uSeed

/-- Frozen source statement `thm:sufficiency`, proved below by the constructive witness. -/
def SufficiencyStatement : Prop :=
  ∀ h : RateProfile, AdmissibleProfile h → DyadicSummable h → Achievable.{uE, uΩ, uSeed} h
/-- Constructive form asserted by Algorithm 1 and the sufficiency proof. -/
def ConstructiveSufficiencyStatement : Prop :=
  ∀ h : RateProfile, AdmissibleProfile h → DyadicSummable h →
    ∀ L R σ : ℝ, 0 < L → 0 < R → 0 < σ →
      NonnegativeSchedule (dyadicSchedule h L R σ) ∧
      ∀ α : ℝ, 0 < α → α < 1 → ∃ C : ℝ,
        UniformCoverage.{uE, uΩ, uSeed} L R σ (dyadicSchedule h L R σ) α
          (fun n => C * cappedRate h n)

theorem constructiveSufficiency_proved : ConstructiveSufficiencyStatement := by
  intro h hh hs L R σ hL hR hσ
  refine ⟨fun t => (dyadicSchedule_bounds hh hs hL hR hσ t).1, ?_⟩
  intro α hα0 hα1
  let Cr := (81 / 4 : ℝ) * L * R ^ 2 * Real.log (4 / α)
  let C := max (prefixConstant h L R σ α) (max (latterConstant h L R σ α) Cr)
  refine ⟨C, ?_⟩
  intro P
  apply (sufficiencyEvent_measure hh hs hL hR hσ hα0 hα1 P).trans
  apply MeasureTheory.measure_mono
  intro ω hω n
  have hpre : prefixConstant h L R σ α ≤ C := le_max_left _ _
  have hlat : latterConstant h L R σ α ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hrad : Cr ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  by_cases hn : (n : ℕ) < prefixCut h L R σ
  · exact ((prefixAbsorption_proved h hh hs L R σ α hL hR hσ hα0 hα1).2 P ω
      (sufficiencyEvent_subset_prefix P h hω) n hn).trans
      (mul_le_mul_of_nonneg_right hpre (cappedRate_pos hh n).le)
  · have hlate := epochPropagation_proved h hh hs L R σ α hL hR hσ hα0 hα1 P ω hω n (by omega)
    have henv : 0 ≤ rateEnvelope h n := by
      unfold rateEnvelope
      exact div_nonneg (hh.1 n).le (Real.sqrt_nonneg _)
    by_cases hcap : rateEnvelope h n ≤ 1
    · simpa only [cappedRate, min_eq_right hcap] using
        hlate.trans (mul_le_mul_of_nonneg_right hlat henv)
    · have hg := gap_le_distance hL.le P (dyadicSchedule h L R σ) n ω
      have hd := mul_le_mul_of_nonneg_left (hω.1 n) hL.le
      have hb : gap P (dyadicSchedule h L R σ) n ω ≤ Cr := by
        apply hg.trans (hd.trans_eq _)
        dsimp only [Cr]
        ring
      simpa only [cappedRate, min_eq_left (le_of_not_ge hcap), mul_one] using hb.trans hrad

theorem sufficiency_proved : SufficiencyStatement := by
  intro h hh hs
  refine ⟨hh, ?_⟩
  intro L R σ hL hR hσ
  exact ⟨dyadicSchedule h L R σ, constructiveSufficiency_proved h hh hs L R σ hL hR hσ⟩

end TimeUniformSGD
