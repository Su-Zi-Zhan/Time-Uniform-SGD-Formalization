import TimeUniformSGD.Profiles.SmallerSequence
import Mathlib.Data.Nat.Log

namespace TimeUniformSGD
namespace SmallerProfile
set_option autoImplicit false
open Filter Asymptotics

/-- Paper index max(1, floor(log₂ n)), shifted down by one to start at zero. -/
def dyadicSlot (n : ℕ+) : ℕ := Nat.log 2 (n : ℕ) - 1

noncomputable def extend (g : ℕ → ℝ) (n : ℕ+) : ℝ := g (dyadicSlot n)

theorem dyadicSlot_monotone : Monotone dyadicSlot := by
  intro n m hnm
  exact Nat.sub_le_sub_right (Nat.log_mono_right hnm) 1

theorem dyadicSlot_dyadicIndex (j : ℕ) : dyadicSlot (dyadicIndex j) = j := by
  simp [dyadicSlot, dyadicIndex, Nat.log_pow (by norm_num : 1 < (2 : ℕ))]

theorem dyadicSlot_tendsto : Tendsto dyadicSlot atTop atTop := by
  apply tendsto_atTop.mpr
  intro K
  filter_upwards [eventually_ge_atTop (dyadicIndex K)] with n hn
  have he : K+1 ≤ Nat.log 2 (n : ℕ) :=
    (Nat.le_log_iff_pow_le (by norm_num) n.pos.ne').mpr hn
  unfold dyadicSlot
  omega

theorem dyadicIndex_le_of_slot {n : ℕ+} (hn : (2 : ℕ+) ≤ n) :
    dyadicIndex (dyadicSlot n) ≤ n := by
  have hl : 1 ≤ Nat.log 2 (n : ℕ) :=
    (Nat.le_log_iff_pow_le (by norm_num) n.pos.ne').mpr (by
      change (2 : ℕ) ≤ (n : ℕ) at hn
      simpa using hn)
  change 2 ^ (Nat.log 2 (n : ℕ) - 1 + 1) ≤ (n : ℕ)
  rw [Nat.sub_add_cancel hl]
  exact Nat.pow_log_le_self 2 n.pos.ne'

theorem dyadicIndex_tendsto : Tendsto dyadicIndex atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop (n : ℕ)] with j hj
  change (n : ℕ) ≤ 2^(j+1)
  exact hj.trans ((Nat.le_succ j).trans (Nat.le_of_lt Nat.lt_two_pow_self))

theorem extension_isLittleO {h : RateProfile} (hh : AdmissibleProfile h)
    {g : ℕ → ℝ} (hg : ∀ j, 0 < g j)
    (hsmall : IsLittleO atTop g (fun j => h (dyadicIndex j))) :
    IsLittleO atTop (extend g) h := by
  obtain ⟨n0, hmono⟩ := hh.2.1
  apply IsLittleO.of_bound
  intro ε hε
  have h1 := dyadicSlot_tendsto.eventually (hsmall.bound hε)
  have h2 := (dyadicIndex_tendsto.comp dyadicSlot_tendsto).eventually_ge_atTop n0
  filter_upwards [h1, h2, eventually_ge_atTop (2 : ℕ+)] with n hn hnn h2n
  dsimp only [Function.comp_def] at hnn
  have hm := hmono (dyadicIndex (dyadicSlot n)) n hnn (dyadicIndex_le_of_slot h2n)
  rw [Real.norm_eq_abs, abs_of_pos (hg _), Real.norm_eq_abs, abs_of_pos (hh.1 _)] at hn
  change ‖g (dyadicSlot n)‖ ≤ ε * ‖h n‖
  rw [Real.norm_eq_abs, abs_of_pos (hg _), Real.norm_eq_abs, abs_of_pos (hh.1 _)]
  exact hn.trans (mul_le_mul_of_nonneg_left hm hε.le)

/-- All pure sequence properties of the Appendix A profile, independent of any
probability model, sufficiency/necessity theorem, or achievability predicate. -/
theorem exists_smaller_profile {h : RateProfile} (hh : AdmissibleProfile h) (hs : DyadicSummable h) :
    ∃ g : RateProfile, AdmissibleProfile g ∧ DyadicSummable g ∧ IsLittleO atTop g h := by
  have hm : ∃ N : ℕ, ∀ i j, N ≤ i → i ≤ j → h (dyadicIndex i) ≤ h (dyadicIndex j) := by
    obtain ⟨n0, hn0⟩ := hh.2.1
    refine ⟨(n0 : ℕ), fun i j hi hij => hn0 _ _ ?_ ?_⟩
    · change (n0 : ℕ) ≤ 2^(i+1)
      exact hi.trans ((Nat.le_succ i).trans (Nat.le_of_lt Nat.lt_two_pow_self))
    · change 2^(i+1) ≤ 2^(j+1)
      exact Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hij)
  obtain ⟨g, hg, hgmono, hgsum, hgsmall⟩ :=
    exists_smaller_sequence (fun j => hh.1 (dyadicIndex j)) hm hs
  have hsmall := extension_isLittleO hh hg hgsmall
  refine ⟨extend g, ⟨fun n => hg _, ⟨1, fun m n _ hmn => hgmono (dyadicSlot_monotone hmn)⟩,
    hsmall.trans hh.2.2⟩, ?_, hsmall⟩
  simpa only [DyadicSummable, extend, dyadicSlot_dyadicIndex] using hgsum

end SmallerProfile
end TimeUniformSGD
