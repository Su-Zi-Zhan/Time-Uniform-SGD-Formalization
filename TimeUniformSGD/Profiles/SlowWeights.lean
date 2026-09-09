import TimeUniformSGD.Basic.ProfileLimits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Appendix A's slow block weights. This file has no achievability or frontier dependency. -/
namespace TimeUniformSGD
namespace SmallerProfile
set_option autoImplicit false
open Filter

def thresholds (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => N 0 + 1
  | k+1 => max (N (k+1)) (thresholds N k + 1)

theorem thresholds_strictMono (N : ℕ → ℕ) : StrictMono (thresholds N) := by
  apply strictMono_nat_of_lt_succ
  intro k
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)

theorem thresholds_ge (N : ℕ → ℕ) (k : ℕ) : N k ≤ thresholds N k := by
  cases k with
  | zero => exact Nat.le_succ _
  | succ k => exact le_max_left _ _

noncomputable def blockWeight (J : ℕ → ℕ) (n : ℕ) : ℝ :=
  1 + ∑ k ∈ Finset.range (n+1), if J k ≤ n then (1 : ℝ) else 0

theorem blockWeight_pos (J : ℕ → ℕ) (n : ℕ) : 0 < blockWeight J n := by
  unfold blockWeight
  have : 0 ≤ ∑ k ∈ Finset.range (n+1), if J k ≤ n then (1 : ℝ) else 0 :=
    Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  linarith

theorem blockWeight_up_to {J : ℕ → ℕ} (hJ : StrictMono J) {n M : ℕ} (hn : n < M) :
    blockWeight J n = 1 + ∑ k ∈ Finset.range M, if J k ≤ n then (1 : ℝ) else 0 := by
  unfold blockWeight
  congr 1
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hn))
  intro k hk hkn
  have hnlt : n < k := by simp only [Finset.mem_range] at hkn; omega
  simp [not_le.mpr (hnlt.trans_le (hJ.id_le k))]

theorem blockWeight_lower {J : ℕ → ℕ} (hJ : StrictMono J) {k n : ℕ} (hn : J k ≤ n) :
    (k : ℝ) + 2 ≤ blockWeight J n := by
  have hkn : k ≤ n := (hJ.id_le k).trans hn
  have hs : ∑ i ∈ Finset.range (k+1), (if J i ≤ n then (1 : ℝ) else 0) = (k : ℝ)+1 := by
    have he : ∀ i ∈ Finset.range (k+1), J i ≤ n := fun i hi =>
      (hJ.monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans hn
    calc
      _ = ∑ i ∈ Finset.range (k+1), (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [he i hi]
      _ = _ := by simp
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hkn))
    (f := fun i => if J i ≤ n then (1 : ℝ) else 0)
    (fun _ _ _ => by split_ifs <;> norm_num)
  rw [hs] at hle
  unfold blockWeight
  linarith

theorem blockWeight_tendsto {J : ℕ → ℕ} (hJ : StrictMono J) :
    Tendsto (blockWeight J) atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  obtain ⟨k, hk⟩ := exists_nat_gt B
  filter_upwards [eventually_ge_atTop (J k)] with n hn
  have := blockWeight_lower hJ hn
  linarith

theorem blockWeight_before_first {J : ℕ → ℕ} (hJ : StrictMono J) {n : ℕ} (hn : n < J 0) :
    blockWeight J n = 1 := by
  unfold blockWeight
  have he : ∀ k, ¬ J k ≤ n := fun k => not_le.mpr (hn.trans_le (hJ.monotone (Nat.zero_le k)))
  simp [he]

/-- On the kth zero-based threshold block the weight is k+2; the initial block has weight 1. -/
theorem blockWeight_on_block {J : ℕ → ℕ} (hJ : StrictMono J) {k n : ℕ}
    (hn : J k ≤ n) (hn1 : n < J (k+1)) : blockWeight J n = (k : ℝ)+2 := by
  have hkn : k ≤ n := (hJ.id_le k).trans hn
  have he : (∑ i ∈ Finset.range (k+1), if J i ≤ n then (1 : ℝ) else 0) =
      ∑ i ∈ Finset.range (n+1), if J i ≤ n then (1 : ℝ) else 0 := by
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkn))
    intro i hi hik
    have hki : k+1 ≤ i := by simpa only [Finset.mem_range, not_lt] using hik
    simp [not_le.mpr (hn1.trans_le (hJ.monotone hki))]
  unfold blockWeight
  rw [← he]
  have hsum : (∑ i ∈ Finset.range (k+1), if J i ≤ n then (1 : ℝ) else 0) = (k : ℝ)+1 := by
    calc
      _ = ∑ i ∈ Finset.range (k+1), (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [(hJ.monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans hn]
      _ = _ := by simp
  rw [hsum]
  ring

theorem blockWeight_monotone {J : ℕ → ℕ} (hJ : StrictMono J) : Monotone (blockWeight J) := by
  intro n m hnm
  rw [blockWeight_up_to hJ (Nat.lt_succ_of_le hnm), blockWeight]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro k hk
  split_ifs with hkn hkm hkm <;> try norm_num
  exact False.elim (hkm (hkn.trans hnm))

theorem weighted_partial_sum {a : ℕ → ℝ} {J : ℕ → ℕ} (hJ : StrictMono J)
    (M : ℕ) :
    (∑ n ∈ Finset.range M, blockWeight J n * a n) =
      (∑ n ∈ Finset.range M, a n) +
        ∑ k ∈ Finset.range M, ∑ n ∈ Finset.range M, if J k ≤ n then a n else 0 := by
  calc
    _ = ∑ n ∈ Finset.range M,
        (1 + ∑ k ∈ Finset.range M, if J k ≤ n then (1 : ℝ) else 0) * a n := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [blockWeight_up_to hJ (Finset.mem_range.mp hn)]
    _ = _ := by
      simp_rw [add_mul, Finset.sum_mul, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_add_distrib, Finset.sum_comm]

theorem filtered_sum_le_tail {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hs : Summable a)
    (M K : ℕ) :
    (∑ n ∈ Finset.range M, if K ≤ n then a n else 0) ≤
      (∑' n, a n) - ∑ n ∈ Finset.range K, a n := by
  classical
  let B := (Finset.range M).filter (fun n => K ≤ n)
  have hd : Disjoint (Finset.range K) B := by
    apply Finset.disjoint_left.mpr
    intro n hn hB
    have h1 := Finset.mem_range.mp hn
    have h2 := (Finset.mem_filter.mp hB).2
    omega
  have ht : (∑ n ∈ Finset.range K, a n) + (∑ n ∈ B, a n) ≤ ∑' n, a n := by
    rw [← Finset.sum_union hd]
    exact hs.sum_le_tsum _ (fun n _ => ha n)
  have he : (∑ n ∈ Finset.range M, if K ≤ n then a n else 0) = ∑ n ∈ B, a n := by
    exact (Finset.sum_filter _ _).symm
  rw [he]
  linarith

/-- Increasing tail thresholds give positive, monotone, divergent block weights
whose product with the original summable nonnegative sequence stays summable. -/
theorem exists_slow_weights {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hs : Summable a) :
    ∃ J : ℕ → ℕ, StrictMono J ∧
      (∀ k, (∑' n, a n) - ∑ n ∈ Finset.range (J k), a n ≤
        ((1 : ℝ)/2)^k / ((k : ℝ)+1)^2) ∧
      (∀ n, 0 < blockWeight J n) ∧ Monotone (blockWeight J) ∧
      Tendsto (blockWeight J) atTop atTop ∧ Summable (fun n => blockWeight J n * a n) := by
  have ht : Tendsto (fun K => (∑' n, a n) - ∑ n ∈ Finset.range K, a n) atTop (nhds 0) := by
    have hc : Tendsto (fun _ : ℕ => ∑' n, a n) atTop (nhds (∑' n, a n)) := tendsto_const_nhds
    simpa using hc.sub hs.hasSum.tendsto_sum_nat
  have hex : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      (∑' n, a n) - ∑ i ∈ Finset.range n, a i ≤ ((1 : ℝ)/2)^k / ((k : ℝ)+1)^2 := by
    intro k
    have hp : (0 : ℝ) < ((1 : ℝ)/2)^k / ((k : ℝ)+1)^2 := by positivity
    exact eventually_atTop.mp ((ht.eventually (gt_mem_nhds hp)).mono (fun _ hx => hx.le))
  choose N hN using hex
  let J := thresholds N
  have hJ : StrictMono J := thresholds_strictMono N
  have htail (k : ℕ) := hN k (J k) (thresholds_ge N k)
  refine ⟨J, hJ, htail, blockWeight_pos J, blockWeight_monotone hJ, blockWeight_tendsto hJ, ?_⟩
  apply summable_of_sum_range_le (fun n => mul_nonneg (blockWeight_pos J n).le (ha n))
    (c := (∑' n, a n) + 2)
  intro M
  rw [weighted_partial_sum hJ]
  apply add_le_add (hs.sum_le_tsum _ (fun n _ => ha n))
  calc
    _ ≤ ∑ k ∈ Finset.range M, ((1 : ℝ)/2)^k := by
      apply Finset.sum_le_sum
      intro k hk
      apply (filtered_sum_le_tail ha hs M (J k)).trans
      apply (htail k).trans
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      apply div_le_self (by positivity)
      nlinarith
    _ ≤ 2 := by
      simpa only [tsum_geometric_two] using
        summable_geometric_two.sum_le_tsum (Finset.range M) (fun n _ => by positivity)

end SmallerProfile
end TimeUniformSGD
