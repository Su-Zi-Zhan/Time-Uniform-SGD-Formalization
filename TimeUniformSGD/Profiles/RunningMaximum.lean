import TimeUniformSGD.Basic.ProfileLimits
import Mathlib.Tactic.Linarith

namespace TimeUniformSGD
namespace SmallerProfile
set_option autoImplicit false
open Filter Asymptotics

noncomputable def runningMax (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => r 0
  | n+1 => max (runningMax r n) (r (n+1))

theorem le_runningMax (r : ℕ → ℝ) (n : ℕ) : r n ≤ runningMax r n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_right _ _

theorem runningMax_monotone (r : ℕ → ℝ) : Monotone (runningMax r) := by
  apply monotone_nat_of_le_succ
  intro n
  exact le_max_left _ _

theorem runningMax_le {r : ℕ → ℝ} {n : ℕ} {B : ℝ} (h : ∀ i ≤ n, r i ≤ B) :
    runningMax r n ≤ B := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => exact max_le (ih (fun i hi => h i (hi.trans (Nat.le_succ _)))) (h _ le_rfl)

theorem runningMax_pos {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (n : ℕ) :
    0 < runningMax r n := (hr n).trans_le (le_runningMax r n)

/-- Taking a running maximum preserves little-o against a positive divergent
eventually nondecreasing sequence, including an arbitrary finite initial prefix. -/
theorem runningMax_isLittleO {r h : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hh : ∀ n, 0 < h n)
    (hmono : ∃ N, ∀ i j, N ≤ i → i ≤ j → h i ≤ h j)
    (hdiv : Tendsto h atTop atTop) (hsmall : IsLittleO atTop r h) :
    IsLittleO atTop (runningMax r) h := by
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨N0, hm⟩ := hmono
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hsmall.bound hε)
  let N := max N0 N1
  have hlarge := hdiv.eventually_ge_atTop (runningMax r N / ε)
  filter_upwards [eventually_ge_atTop N, hlarge] with n hn hlarge
  rw [Real.norm_eq_abs, abs_of_pos (runningMax_pos hr n), Real.norm_eq_abs, abs_of_pos (hh n)]
  apply runningMax_le
  intro i hin
  by_cases hi : i ≤ N
  · have hri := (le_runningMax r i).trans (runningMax_monotone r hi)
    have hb : runningMax r N ≤ ε * h n := by
      have := (div_le_iff₀ hε).mp hlarge
      linarith
    exact hri.trans hb
  · have hNi : N ≤ i := le_of_not_ge hi
    have hb := hN1 i ((le_max_right _ _).trans hNi)
    rw [Real.norm_eq_abs, abs_of_pos (hr i), Real.norm_eq_abs, abs_of_pos (hh i)] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (hm i n ((le_max_left _ _).trans hNi) hin) hε.le)

/-- Reciprocal-square summability of a positive sequence forces it to infinity. -/
theorem tendsto_atTop_of_reciprocal_sq {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hs : Summable (fun n => 1 / h n ^ 2)) : Tendsto h atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  let K := max B 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have he := hs.tendsto_atTop_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / K^2 by positivity))
  filter_upwards [he] with n hn
  have hlt : K < h n := by
    by_contra hnot
    have hle : h n ≤ K := le_of_not_gt hnot
    have hsq : h n ^ 2 ≤ K ^ 2 := by nlinarith [hh n]
    exact (not_lt_of_ge (one_div_le_one_div_of_le (sq_pos_of_pos (hh n)) hsq)) hn
  exact (le_max_left B 1).trans hlt.le

end SmallerProfile
end TimeUniformSGD
