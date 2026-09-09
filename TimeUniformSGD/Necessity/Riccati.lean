import TimeUniformSGD.Basic.StepSums
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace TimeUniformSGD
set_option autoImplicit false
open Filter

noncomputable def riccatiSequence (κ a : ℝ) (h : ℕ → ℝ) (s : ℕ) : ℕ → ℝ
  | 0 => a
  | n+1 => riccatiSequence κ a h s n + κ*(riccatiSequence κ a h s n)^2/(h (s+n))^2

theorem riccatiSequence_pos {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a) (h : ℕ → ℝ) (s n : ℕ) :
    0 < riccatiSequence κ a h s n := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    change 0 < riccatiSequence κ a h s n+κ*(riccatiSequence κ a h s n)^2/(h (s+n))^2
    exact add_pos_of_pos_of_nonneg ih (div_nonneg (mul_nonneg hκ.le (sq_nonneg _)) (sq_nonneg _))

theorem riccatiSequence_sum (κ a : ℝ) (h : ℕ → ℝ) (s n : ℕ) :
    riccatiSequence κ a h s n = a+κ*∑ i ∈ Finset.range n, (riccatiSequence κ a h s i)^2/(h (s+i))^2 := by
  induction n with
  | zero => simp [riccatiSequence]
  | succ n ih =>
    rw [riccatiSequence,Finset.sum_range_succ]
    conv_lhs => lhs; rw [ih]
    ring

theorem riccati_comparison {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a) (Q h : ℕ → ℝ) (s : ℕ)
    (hrec : ∀ n, a+κ*(∑ j ∈ Finset.Ico s (s+n), (Q j)^2/(h j)^2) ≤ Q (s+n)) :
    ∀ n, riccatiSequence κ a h s n ≤ Q (s+n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [riccatiSequence_sum]
    apply le_trans _ (hrec n)
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ hκ.le
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    apply Finset.sum_le_sum
    intro i hi
    have hp := riccatiSequence_pos hκ ha h s i
    have hi' := ih i (Finset.mem_range.mp hi)
    have hq := hp.le.trans hi'
    have hs := (sq_le_sq₀ hp.le hq).mpr hi'
    simpa only [Nat.add_comm] using div_le_div_of_nonneg_right hs (sq_nonneg (h (s+i)))

theorem riccati_reciprocal_step {κ T H : ℝ} (hκ : 0 < κ) (hT : 0 < T) (hH : 0 < H)
    (hsmall : κ*T/H^2 ≤ 1) :
    κ/(2*H^2) ≤ 1/T-1/(T+κ*T^2/H^2) := by
  have hnext : 0 < T+κ*T^2/H^2 := by positivity
  have hd : 0 < 1+κ*T/H^2 := by positivity
  have he : 1/T-1/(T+κ*T^2/H^2) = (κ/H^2)/(1+κ*T/H^2) := by
    field_simp
    <;> ring
  rw [he]
  calc _ = (κ/H^2)/2 := by ring
       _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hd (by linarith)

/-- Only eventual smallness of the reciprocal increment is used. -/
theorem riccati_eventual_summable {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a) (h : ℕ → ℝ)
    (hh : ∀ j, 0 < h j) (s : ℕ)
    (hsmall : ∀ᶠ n in atTop, κ*riccatiSequence κ a h s n/(h (s+n))^2 ≤ 1) :
    Summable (fun j => 1/(h j)^2) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hsmall
  let T := riccatiSequence κ a h s
  have hT : ∀ n, 0 < T n := riccatiSequence_pos hκ ha h s
  have hstep : ∀ n, κ/(2*(h (s+(N+n)))^2) ≤ 1/T (N+n)-1/T (N+(n+1)) := by
    intro n
    have hs := riccati_reciprocal_step hκ (hT (N+n)) (hh _) (hN (N+n) (by omega))
    have he : N+(n+1) = (N+n)+1 := by omega
    rw [he]
    exact hs
  have hsum : Summable (fun n => κ/(2*(h (s+(N+n)))^2)) := by
    apply summable_of_sum_range_le (fun n => by positivity) (c := 1/T N)
    intro n
    have hle := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range n) => hstep i)
    have he : (∑ i ∈ Finset.range n, (1/T (N+i)-1/T (N+(i+1)))) = 1/T N-1/T (N+n) := by
      have ht := Finset.sum_range_sub (fun i => 1/T (N+i)) n
      simp only [Nat.add_zero] at ht
      rw [Finset.sum_sub_distrib] at ht ⊢
      linarith
    rw [he] at hle
    exact hle.trans (sub_le_self _ (one_div_nonneg.mpr (hT _).le))
  have ht : Summable (fun n => 1/(h (n+(s+N)))^2) := by
    convert hsum.mul_left (2/κ) using 1 <;> try rfl
    ext n
    simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    field_simp
  exact (summable_nat_add_iff (s+N)).mp ht

def RiccatiSummabilityStatement : Prop :=
  ∀ Q h : ℕ → ℝ, (∀ j, 0 < h j) → ∀ κ a : ℝ, 0 < κ → 0 < a → ∀ m : ℕ,
    (∀ J : ℕ, m < J → a+κ*(∑ j ∈ Finset.Ico (m+1) J, (Q j)^2/(h j)^2) ≤ Q J) →
    (∃ C : ℝ, ∀ᶠ J : ℕ in atTop, Q J ≤ C*(h J)^2/(J:ℝ)) →
    Summable (fun j => 1/(h j)^2)

theorem riccatiSummability_proved : RiccatiSummabilityStatement := by
  intro Q h hh κ a hκ ha m hrec hupper
  let s := m+1
  have hcomp := riccati_comparison hκ ha Q h s (fun n => hrec (s+n) (by omega))
  obtain ⟨C,hC⟩ := hupper
  have hs : Tendsto (fun n : ℕ => s+n) atTop atTop := by simpa only [Nat.add_comm] using tendsto_add_atTop_nat s
  have hlim : Tendsto (fun n : ℕ => κ*C/((s+n:ℕ):ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).comp hs)
  apply riccati_eventual_summable hκ ha h hh s
  filter_upwards [hs.eventually hC,hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn hsmall
  have hH : 0 < (h (s+n))^2 := sq_pos_of_pos (hh _)
  have hbound := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((hcomp n).trans hn) hκ.le) hH.le
  have heq : κ*(C*(h (s+n))^2/((s+n:ℕ):ℝ))/(h (s+n))^2 = κ*C/((s+n:ℕ):ℝ) := by
    field_simp [(hh (s+n)).ne']
  rw [heq] at hbound
  exact hbound.trans hsmall.le

end TimeUniformSGD
