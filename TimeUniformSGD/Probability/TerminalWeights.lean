import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Zero-based versions of the remaining-time weights used in Appendix B.1. -/
namespace TimeUniformSGD

set_option autoImplicit false

noncomputable def harmonic (T : ℕ) : ℝ :=
  ∑ i ∈ Finset.range T, 1 / ((i : ℝ) + 1)

/-- `normTheta T i = a_{i+1}/a_*` for the norm martingale construction. -/
noncomputable def normTheta (T i : ℕ) : ℝ :=
  2 / ((T - i + 1 : ℕ) : ℝ)

theorem normTheta_nonneg (T i : ℕ) : 0 ≤ normTheta T i := by
  unfold normTheta
  positivity

theorem normTheta_le_one {T i : ℕ} (hi : i < T) : normTheta T i ≤ 1 := by
  unfold normTheta
  have hnat : 2 ≤ T - i + 1 := by omega
  have hreal : (2 : ℝ) ≤ (T - i + 1 : ℕ) := by exact_mod_cast hnat
  rw [div_le_one (by positivity : (0 : ℝ) < (T - i + 1 : ℕ))]
  exact hreal

theorem sum_normTheta_le_harmonic (T : ℕ) :
    (∑ i ∈ Finset.range T, normTheta T i) ≤ 2 * harmonic T := by
  calc
    (∑ i ∈ Finset.range T, normTheta T i) =
        ∑ i ∈ Finset.range T, normTheta T (T - 1 - i) :=
      (Finset.sum_range_reflect (normTheta T) T).symm
    _ = ∑ i ∈ Finset.range T, 2 / ((i : ℝ) + 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hit : i < T := Finset.mem_range.mp hi
      unfold normTheta
      congr 2
      norm_num
      exact_mod_cast (show T - (T - 1 - i) + 1 = i + 2 by omega)
    _ ≤ ∑ i ∈ Finset.range T, 2 / ((i : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro i hi
      gcongr
      norm_num
    _ = 2 * harmonic T := by
      rw [harmonic, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem harmonic_nonneg (T : ℕ) : 0 ≤ harmonic T := by
  unfold harmonic
  positivity

theorem harmonic_pos {T : ℕ} (hT : 0 < T) : 0 < harmonic T := by
  unfold harmonic
  exact Finset.sum_pos' (fun i _ => by positivity) ⟨0, Finset.mem_range.mpr hT, by norm_num⟩

theorem one_le_harmonic {T : ℕ} (hT : 0 < T) : 1 ≤ harmonic T := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hT)
  unfold harmonic
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_add, div_one]
  have hs : 0 ≤ ∑ i ∈ Finset.range n, 1 / (((i + 1 : ℕ) : ℝ) + 1) := by positivity
  norm_num at hs ⊢
  linarith

/-- `v_{t-1}` at zero-based stochastic time `i=t-1`, including the special `v₀=v₁`. -/
noncomputable def terminalPrevV (T i : ℕ) : ℝ :=
  if i = 0 then 2 / ((T : ℝ) * (T + 1))
  else 2 / (((T - i : ℕ) : ℝ) + 1) / (((T - i : ℕ) : ℝ) + 2)

/-- `w_t v_{t-1}` at zero-based stochastic time `i=t-1`. -/
noncomputable def directionCoeff (T i : ℕ) : ℝ :=
  (T - i : ℕ) * terminalPrevV T i

theorem terminalPrevV_nonneg (T i : ℕ) : 0 ≤ terminalPrevV T i := by
  unfold terminalPrevV
  split_ifs
  · positivity
  · positivity

theorem directionCoeff_nonneg (T i : ℕ) : 0 ≤ directionCoeff T i := by
  unfold directionCoeff
  exact mul_nonneg (Nat.cast_nonneg _) (terminalPrevV_nonneg T i)

theorem directionCoeff_zero {T : ℕ} (hT : 0 < T) :
    directionCoeff T 0 = 2 / ((T : ℝ) + 1) := by
  unfold directionCoeff terminalPrevV
  simp only [Nat.sub_zero, if_true]
  field_simp

theorem directionCoeff_sq_le {T i : ℕ} (hi0 : 0 < i) (hiT : i < T) :
    directionCoeff T i ^ 2 ≤ 2 * terminalPrevV T i := by
  have hne : i ≠ 0 := Nat.ne_of_gt hi0
  let w : ℝ := (T - i : ℕ)
  have hw : 1 ≤ w := by
    dsimp [w]
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.sub_ne_zero_iff_lt.mpr hiT))
  have hd1 : 0 < w + 1 := by linarith
  have hd2 : 0 < w + 2 := by linarith
  unfold directionCoeff terminalPrevV
  simp only [if_neg hne]
  change (w * (2 / (w + 1) / (w + 2))) ^ 2 ≤ 2 * (2 / (w + 1) / (w + 2))
  field_simp
  nlinarith [sq_nonneg w]

theorem sum_range_remaining (n : ℕ) :
    (∑ i ∈ Finset.range n, ((n - i : ℕ) : ℝ)) =
      (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hsum : (∑ i ∈ Finset.range n, (((n + 1) - i : ℕ) : ℝ)) =
        ∑ i ∈ Finset.range n, (((n - i : ℕ) : ℝ) + 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < n := Finset.mem_range.mp hi
      have hn : n + 1 - i = (n - i) + 1 := by omega
      rw [hn, Nat.cast_add, Nat.cast_one]
    rw [hsum, Finset.sum_add_distrib, ih]
    simp
    ring

theorem sum_Ico_remaining {T s : ℕ} (hs : s ≤ T) :
    (∑ i ∈ Finset.Ico s T, ((T - i : ℕ) : ℝ)) =
      ((T - s : ℕ) : ℝ) * (((T - s : ℕ) : ℝ) + 1) / 2 := by
  rw [Finset.sum_Ico_reflect (fun j : ℕ => (j : ℝ)) s (m := T) (n := T) (by omega)]
  have hlow : T + 1 - T = 1 := by omega
  have hhigh : T + 1 - s = (T - s) + 1 := by omega
  rw [hlow, hhigh, Finset.sum_Ico_eq_sub _ (by omega)]
  simp only [Finset.sum_range_one, Nat.cast_zero, sub_zero]
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
  rw [show (∑ x ∈ Finset.range (T - s), ((x : ℝ) + 1)) =
      ∑ x ∈ Finset.range (T - s), (((x + 1 : ℕ) : ℝ)) by
    apply Finset.sum_congr rfl
    intro x hx
    norm_num]
  rw [← Finset.sum_range_reflect (fun j : ℕ => ((j + 1 : ℕ) : ℝ)) (T - s)]
  convert sum_range_remaining (T - s) using 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < T - s := Finset.mem_range.mp hi
  have hn : T - s - 1 - i + 1 = T - s - i := by omega
  rw [hn]

theorem terminalPrevV_succ_formula {T i : ℕ} (hi : i < T) :
    terminalPrevV T (i + 1) =
      2 / (((T - i : ℕ) : ℝ) * (((T - i : ℕ) : ℝ) + 1)) := by
  unfold terminalPrevV
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  have hsub1 : T - (i + 1) + 1 = T - i := by omega
  have hsub2 : T - (i + 1) + 2 = T - i + 1 := by omega
  have hcast1 : ((T - (i + 1) : ℕ) : ℝ) + 1 = (T - i : ℕ) := by exact_mod_cast hsub1
  have hcast2 : ((T - (i + 1) : ℕ) : ℝ) + 2 = ((T - i : ℕ) : ℝ) + 1 := by
    exact_mod_cast hsub2
  rw [hcast1, hcast2]
  have hn : (0 : ℝ) < (T - i : ℕ) := by exact_mod_cast (Nat.sub_pos_of_lt hi)
  field_simp [hn.ne']

theorem terminalPrevV_pos {T i : ℕ} (hT : 0 < T) : 0 < terminalPrevV T i := by
  unfold terminalPrevV
  split_ifs
  · positivity
  · positivity

theorem terminalPrevV_mono {T i : ℕ} (hT : 0 < T) (hi : i < T) :
    terminalPrevV T i ≤ terminalPrevV T (i + 1) := by
  rw [terminalPrevV_succ_formula hi]
  by_cases hi0 : i = 0
  · subst i
    unfold terminalPrevV
    simp only [if_true, Nat.sub_zero]
    ring_nf
    exact le_rfl
  · unfold terminalPrevV
    simp only [if_neg hi0]
    let n : ℝ := (T - i : ℕ)
    have hn : 1 ≤ n := by
      dsimp [n]
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.sub_ne_zero_iff_lt.mpr hi))
    change 2 / (n + 1) / (n + 2) ≤ 2 / (n * (n + 1))
    field_simp
    nlinarith

theorem terminalNormCoeff {T i : ℕ} (hi : i < T) :
    ((T - i : ℕ) : ℝ) * terminalPrevV T (i + 1) = normTheta T i := by
  rw [terminalPrevV_succ_formula hi]
  unfold normTheta
  have hn : (0 : ℝ) < (T - i : ℕ) := by
    exact_mod_cast (Nat.sub_pos_of_lt hi)
  norm_num [Nat.cast_add]
  field_simp [hn.ne']

theorem terminalPrevV_at_end {T : ℕ} (hT : 0 < T) : terminalPrevV T T = 1 := by
  unfold terminalPrevV
  simp only [if_neg (Nat.ne_of_gt hT), Nat.sub_self, Nat.cast_zero, zero_add]
  norm_num

noncomputable def terminalWeight (T i : ℕ) : ℝ := (T - i : ℕ)

theorem terminalWeight_nonneg (T i : ℕ) : 0 ≤ terminalWeight T i := by
  unfold terminalWeight
  positivity

theorem sum_terminalWeight (T : ℕ) :
    (∑ i ∈ Finset.range T, terminalWeight T i) =
      (T : ℝ) * ((T : ℝ) + 1) / 2 := sum_range_remaining T

theorem sum_Ico_terminalWeight {T s : ℕ} (hs : s ≤ T) :
    (∑ i ∈ Finset.Ico s T, terminalWeight T i) =
      ((T - s : ℕ) : ℝ) * (((T - s : ℕ) : ℝ) + 1) / 2 :=
  sum_Ico_remaining hs

theorem terminalWeight_succ {T i : ℕ} (hi : i < T) :
    terminalWeight T (i + 1) = terminalWeight T i - 1 := by
  unfold terminalWeight
  have hn : T - (i + 1) + 1 = T - i := by omega
  have hc : (((T - (i + 1) : ℕ) : ℝ) + 1) = (T - i : ℕ) := by exact_mod_cast hn
  linarith

theorem terminal_normalization_exact {T : ℕ} (hT : 0 < T) (γ : ℝ) :
    terminalPrevV T 0 *
      (∑ i ∈ Finset.range T, terminalWeight T i * γ) = γ := by
  rw [← Finset.sum_mul, sum_terminalWeight]
  unfold terminalPrevV
  simp only [if_true]
  have hTc : (T : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hT)
  field_simp [hTc]

theorem terminal_cancellation_exact {T s : ℕ} (hT : 0 < T)
    (hs : s ∈ Finset.range T) (γ : ℝ) :
    (terminalPrevV T (s + 1) - terminalPrevV T s) *
        (∑ i ∈ Finset.Ico s T, terminalWeight T i * γ) =
      if s = 0 then 0
      else terminalWeight T (s - 1) * γ * terminalPrevV T s := by
  have hsT : s < T := Finset.mem_range.mp hs
  rw [← Finset.sum_mul, sum_Ico_terminalWeight (Nat.le_of_lt hsT)]
  rw [terminalPrevV_succ_formula hsT]
  by_cases hs0 : s = 0
  · subst s
    simp only [if_true, Nat.sub_zero]
    unfold terminalPrevV
    simp only [if_true]
    ring
  · simp only [if_neg hs0]
    unfold terminalPrevV terminalWeight
    simp only [if_neg hs0]
    let n : ℝ := (T - s : ℕ)
    have hn : 1 ≤ n := by
      dsimp [n]
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.sub_ne_zero_iff_lt.mpr hsT))
    have hprev : ((T - (s - 1) : ℕ) : ℝ) = n + 1 := by
      dsimp [n]
      exact_mod_cast (show T - (s - 1) = T - s + 1 by omega)
    rw [hprev]
    change (2 / (n * (n + 1)) - 2 / (n + 1) / (n + 2)) *
        (n * (n + 1) / 2 * γ) = (n + 1) * γ * (2 / (n + 1) / (n + 2))
    field_simp
    ring

theorem terminal_last_exact {T : ℕ} (hT : 0 < T) (γ : ℝ) :
    terminalWeight T (T - 1) * γ * terminalPrevV T T = γ := by
  rw [terminalPrevV_at_end hT]
  unfold terminalWeight
  have hsub : T - (T - 1) = 1 := by omega
  rw [hsub]
  norm_num

theorem log_confidence_penalty_le_four :
    Real.log 9 + 8 * Real.log (9 / 8) ≤ 4 := by
  have hprod : (9 : ℝ) * (9 / 8 : ℝ) ^ 8 ≤ Real.exp 4 := by
    have hs := Real.sum_le_exp_of_nonneg (x := (4 : ℝ)) (by norm_num) 5
    norm_num at hs ⊢
    exact hs.trans' (by norm_num)
  have hlog : Real.log ((9 : ℝ) * (9 / 8 : ℝ) ^ 8) ≤ 4 :=
    (Real.log_le_iff_le_exp (by positivity)).mpr hprod
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
  norm_num at hlog
  exact hlog

theorem terminal_initial_terms_le {D γ : ℝ} {T : ℕ}
    (hD : 0 ≤ D) (hγ : 0 < γ) (hT : 0 < T) :
    2 * D / (γ * ((T : ℝ) + 1)) +
        2 * D / (γ * ((T : ℝ) + 1) ^ 2) ≤
      4 * D / (γ * (T : ℝ)) := by
  have hTc : (0 : ℝ) < T := by exact_mod_cast hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  field_simp [hγ.ne', hTc.ne']
  nlinarith [sq_nonneg ((T : ℝ) - 1)]

end TimeUniformSGD
