import TimeUniformSGD.Necessity.Context
import TimeUniformSGD.Basic.ProfileLimits
import TimeUniformSGD.Necessity.EpochCeiling
import Mathlib.Data.PNat.Interval

namespace TimeUniformSGD
set_option autoImplicit false
universe uE uΩ uSeed
open Filter

theorem epochEnvelope_values_eq_image (h : RateProfile) (j : ℕ) :
    {v : ℝ | ∃ n : ℕ+, dyadicTime j ≤ (n:ℕ) ∧ (n:ℕ) ≤ dyadicTime (j+1) ∧
      v = h n * Real.sqrt ((dyadicTime j:ℝ)/(n:ℝ))} =
      (fun n : ℕ+ => h n * Real.sqrt ((dyadicTime j:ℝ)/(n:ℝ))) ''
        Set.Icc (dyadicPNat j) (dyadicPNat (j+1)) := by
  ext v
  constructor
  · rintro ⟨n,hn,hn',rfl⟩
    exact ⟨n,⟨hn,hn'⟩,rfl⟩
  · rintro ⟨n,⟨hn,hn'⟩,rfl⟩
    exact ⟨n,hn,hn',rfl⟩

theorem epochEnvelope_bddAbove (h : RateProfile) (j : ℕ) :
    BddAbove {v : ℝ | ∃ n : ℕ+, dyadicTime j ≤ (n:ℕ) ∧ (n:ℕ) ≤ dyadicTime (j+1) ∧
      v = h n * Real.sqrt ((dyadicTime j:ℝ)/(n:ℝ))} := by
  rw [epochEnvelope_values_eq_image]
  exact (Set.finite_Icc _ _).image _ |>.bddAbove

theorem epochEnvelope_nonempty (h : RateProfile) (j : ℕ) :
    {v : ℝ | ∃ n : ℕ+, dyadicTime j ≤ (n:ℕ) ∧ (n:ℕ) ≤ dyadicTime (j+1) ∧
      v = h n * Real.sqrt ((dyadicTime j:ℝ)/(n:ℝ))}.Nonempty := by
  refine ⟨_, dyadicPNat j, le_rfl, dyadicTime_mono (Nat.le_succ j), rfl⟩

theorem le_epochEnvelope (h : RateProfile) (j : ℕ) (n : ℕ+)
    (hn : dyadicTime j ≤ (n:ℕ)) (hn' : (n:ℕ) ≤ dyadicTime (j+1)) :
    h n * Real.sqrt ((dyadicTime j:ℝ)/(n:ℝ)) ≤ epochEnvelope h j :=
  le_csSup (epochEnvelope_bddAbove h j) ⟨n,hn,hn',rfl⟩

theorem epochProfile_le_epochEnvelope (h : RateProfile) (j : ℕ) :
    epochProfile h j ≤ epochEnvelope h j := by
  have hp : (dyadicTime j:ℝ) ≠ 0 := by exact_mod_cast (dyadicTime_pos j).ne'
  have hh := le_epochEnvelope h j (dyadicPNat j) le_rfl (dyadicTime_mono (Nat.le_succ j))
  change epochProfile h j * Real.sqrt ((dyadicTime j:ℝ)/(dyadicTime j:ℝ)) ≤ epochEnvelope h j at hh
  simpa only [div_self hp, Real.sqrt_one, mul_one] using hh

theorem epochEnvelope_pos {h : RateProfile} (hh : ∀ n, 0 < h n) (j : ℕ) :
    0 < epochEnvelope h j := (hh (dyadicPNat j)).trans_le (epochProfile_le_epochEnvelope h j)

theorem epochEnvelope_eventually_le_next {h : RateProfile} (hh : AdmissibleProfile h) :
    ∀ᶠ j in atTop, epochEnvelope h j ≤ epochProfile h (j+1) := by
  obtain ⟨n₀,hmono⟩ := hh.2.1
  filter_upwards [dyadicPNat_tendsto.eventually (eventually_ge_atTop n₀)] with j hj
  apply csSup_le (epochEnvelope_nonempty h j)
  rintro v ⟨n,hn,hn',rfl⟩
  have hpn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hnR : (dyadicTime j:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hs : Real.sqrt ((dyadicTime j:ℝ)/(n:ℝ)) ≤ 1 := by
    apply Real.sqrt_le_one.mpr
    exact (div_le_one hpn).mpr hnR
  have hhn : h n ≤ epochProfile h (j+1) := hmono n (dyadicPNat (j+1)) (hj.trans hn) hn'
  have hp := mul_le_mul_of_nonneg_left hs (hh.1 n).le
  nlinarith only [hp,hhn]

theorem epochEnvelope_rate_rescale (h : RateProfile) (j : ℕ) (n : ℕ+) :
    (h n * Real.sqrt ((dyadicTime j:ℝ)/(n:ℝ))) / Real.sqrt (dyadicTime j:ℝ) = rateEnvelope h n := by
  have hp : 0 < Real.sqrt (dyadicTime j:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast dyadicTime_pos j)
  rw [Real.sqrt_div (by positivity)]
  unfold rateEnvelope
  field_simp
  <;> ring

theorem epochProfile_rate_next (h : RateProfile) (j : ℕ) :
    epochProfile h (j+1) / Real.sqrt (dyadicTime j:ℝ) =
      Real.sqrt 2 * rateEnvelope h (dyadicPNat (j+1)) := by
  have hp : 0 < Real.sqrt (dyadicTime j:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast dyadicTime_pos j)
  have h2 : Real.sqrt (2:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have he : Real.sqrt (dyadicTime (j+1):ℝ) = Real.sqrt 2 * Real.sqrt (dyadicTime j:ℝ) := by
    rw [dyadicTime_succ, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num)]
  change h (dyadicPNat (j+1)) / Real.sqrt (dyadicTime j:ℝ) =
    Real.sqrt 2 * (h (dyadicPNat (j+1)) / Real.sqrt (dyadicTime (j+1):ℝ))
  rw [he]
  field_simp

theorem epochEnvelope_rate_tendsto_zero {h : RateProfile} (hh : AdmissibleProfile h) :
    Tendsto (fun j => epochEnvelope h j / Real.sqrt (dyadicTime j:ℝ)) atTop (nhds 0) := by
  have ht := ((admissible_rate_tendsto_zero hh).comp dyadicPNat_tendsto).comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun j => Real.sqrt 2 * rateEnvelope h (dyadicPNat (j+1))) atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_def] using ht.const_mul (Real.sqrt 2)
  apply squeeze_zero' (Eventually.of_forall fun j => div_nonneg (epochEnvelope_pos hh.1 j).le (Real.sqrt_nonneg _)) _ hlim
  filter_upwards [epochEnvelope_eventually_le_next hh] with j hj
  rw [← epochProfile_rate_next]
  exact div_le_div_of_nonneg_right hj (Real.sqrt_nonneg _)

theorem toleranceBound_proved : ToleranceBoundStatement.{uE,uΩ,uSeed} := by
  intro h L R σ α η b B n₀ hh
  obtain ⟨hL,hR,hσ,hα,hα1,hh,hη,hb,hB,henv⟩ := hh
  have ht : Tendsto (fun j => B * epochEnvelope h j / Real.sqrt (dyadicTime j:ℝ)) atTop (nhds 0) := by
    simpa only [mul_zero, mul_div_assoc] using (epochEnvelope_rate_tendsto_zero hh).const_mul B
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < L*R^2 by positivity))] with j hj
  exact sublevelRadiusSq_bounds L R _ hL hR (by have := (epochEnvelope_pos hh.1 j).le; positivity) hj.le

theorem boundary_le_epochEnvelope {h L R σ α η b B n₀}
    (hh : NecessityHypotheses.{uE,uΩ,uSeed} h L R σ α η b B n₀) :
    ∀ᶠ j in atTop, ∀ n : ℕ+, dyadicTime j ≤ (n:ℕ) → (n:ℕ) ≤ dyadicTime (j+1) →
      b n ≤ B * epochEnvelope h j / Real.sqrt (dyadicTime j:ℝ) := by
  obtain ⟨hL,hR,hσ,hα,hα1,hh,hη,hb,hB,henv⟩ := hh
  filter_upwards [dyadicPNat_tendsto.eventually (eventually_ge_atTop n₀)] with j hj
  intro n hn hn'
  apply (henv n (hj.trans hn)).trans
  rw [← epochEnvelope_rate_rescale h j n, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_epochEnvelope h j n hn hn') hB.le)
    (Real.sqrt_nonneg _)

end TimeUniformSGD
