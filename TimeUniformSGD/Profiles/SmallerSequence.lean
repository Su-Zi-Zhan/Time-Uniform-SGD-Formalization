import TimeUniformSGD.Profiles.SlowWeights
import TimeUniformSGD.Profiles.RunningMaximum
import Mathlib.Tactic.FieldSimp

namespace TimeUniformSGD
namespace SmallerProfile
set_option autoImplicit false
open Filter Asymptotics

noncomputable def corrected (h c : ℕ → ℝ) (n : ℕ) : ℝ := h n / Real.sqrt (c n)

theorem corrected_pos {h c : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hc : ∀ n, 0 < c n) (n : ℕ) :
    0 < corrected h c n := div_pos (hh n) (Real.sqrt_pos.mpr (hc n))

theorem corrected_isLittleO {h c : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hc : ∀ n, 0 < c n)
    (ht : Tendsto c atTop atTop) : IsLittleO atTop (corrected h c) h := by
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [ht.eventually_ge_atTop ((1/ε)^2)] with n hn
  rw [Real.norm_eq_abs, abs_of_pos (corrected_pos hh hc n), Real.norm_eq_abs, abs_of_pos (hh n)]
  have hroot : 1/ε ≤ Real.sqrt (c n) :=
    (Real.le_sqrt (by positivity) (hc n).le).mpr hn
  have hm := (div_le_iff₀ hε).mp hroot
  apply (div_le_iff₀ (Real.sqrt_pos.mpr (hc n))).mpr
  have hb := mul_le_mul_of_nonneg_left hm (hh n).le
  nlinarith

theorem corrected_reciprocal_sq {h c : ℕ → ℝ}
    (hc : ∀ n, 0 < c n) (n : ℕ) :
    1 / corrected h c n ^ 2 = c n * (1 / h n ^ 2) := by
  unfold corrected
  rw [div_pow, Real.sq_sqrt (hc n).le]
  field_simp

/-- The Appendix A running-maximum construction on dyadic samples, before any
profile extension or use of achievability. -/
theorem exists_smaller_sequence {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hm : ∃ N, ∀ i j, N ≤ i → i ≤ j → h i ≤ h j)
    (hs : Summable (fun n => 1 / h n ^ 2)) :
    ∃ g : ℕ → ℝ, (∀ n, 0 < g n) ∧ Monotone g ∧
      Summable (fun n => 1 / g n ^ 2) ∧ IsLittleO atTop g h := by
  obtain ⟨J, hJ, htail, hc, hcmono, hctop, hcsum⟩ :=
    exists_slow_weights (fun n => by positivity : ∀ n, 0 ≤ 1 / h n ^ 2) hs
  let r := corrected h (blockWeight J)
  let g := runningMax r
  have hr : ∀ n, 0 < r n := corrected_pos hh hc
  have hg : ∀ n, 0 < g n := runningMax_pos hr
  refine ⟨g, hg, runningMax_monotone r, ?_, ?_⟩
  · have hsr : Summable (fun n => 1 / r n ^ 2) := by
      simpa only [r, corrected_reciprocal_sq hc] using hcsum
    apply Summable.of_nonneg_of_le (fun n => by positivity) _ hsr
    intro n
    apply one_div_le_one_div_of_le (sq_pos_of_pos (hr n))
    have hle := le_runningMax r n
    have hp := hr n
    change r n ≤ g n at hle
    nlinarith
  · exact runningMax_isLittleO hr hh hm (tendsto_atTop_of_reciprocal_sq hh hs)
      (corrected_isLittleO hh hc hctop)

end SmallerProfile
end TimeUniformSGD
