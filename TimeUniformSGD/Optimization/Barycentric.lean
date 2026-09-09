import TimeUniformSGD.Optimization.OneStep

/-! Local barycentric geometry and the algebraic identities used by the terminal master proof.
The full terminal weighted-convexity reduction is still a separate proof obligation. -/
namespace TimeUniformSGD

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem barycenter_sub (x q : E) (ρ : ℝ) :
    (1 - ρ) • x + ρ • q - x = ρ • (q - x) := by module

theorem sqDistance_barycenter (x q : E) (ρ : ℝ) :
    sqDistance ((1 - ρ) • x + ρ • q) x = ρ ^ 2 * sqDistance q x := by
  simp only [sqDistance, barycenter_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem sqDistance_barycenter_le (x q : E) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    sqDistance ((1 - ρ) • x + ρ • q) x ≤ ρ * sqDistance q x := by
  rw [sqDistance_barycenter]
  apply mul_le_mul_of_nonneg_right (by nlinarith)
  exact div_nonneg (sq_nonneg _) (by norm_num)

theorem barycentric_one_step [CompleteSpace E] {L : ℝ} (f : SmoothConvexObjective E L)
    (hL : 0 < L) (x ζ q : E) (η ρ : ℝ) (hη : 0 < η) (hsmall : η ≤ 1 / (2 * L))
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    f.f (x - η • (gradient f.f x + ζ)) - f.f ((1 - ρ) • x + ρ • q) ≤
      ρ * inner ℝ ζ (q - x) +
        (ρ * sqDistance q x - sqDistance ((1 - ρ) • x + ρ • q)
          (x - η • (gradient f.f x + ζ))) / η + η * ‖ζ‖ ^ 2 := by
  have h := one_step_inequality f hL x ζ ((1 - ρ) • x + ρ • q) η hη hsmall
  dsimp only at h
  rw [barycenter_sub, inner_smul_right] at h
  have hd := div_le_div_of_nonneg_right
    (sub_le_sub_right (sqDistance_barycenter_le x q ρ hρ hρ1)
      (sqDistance ((1 - ρ) • x + ρ • q) (x - η • (gradient f.f x + ζ)))) hη.le
  linarith

/-- W_previous = b_previous + W_current gives the cancellation coefficient exactly. -/
theorem terminal_parameter_cancellation (C W b : ℝ) (hW : W ≠ 0) (hprev : b + W ≠ 0) :
    (C / W - C / (b + W)) * W = b * (C / (b + W)) := by
  field_simp [hW, hprev]
  ring

theorem terminal_parameter_normalization (C W : ℝ) (hW : W ≠ 0) :
    C / W * W = C := div_mul_cancel₀ C hW

/-- Zero-based local index t here corresponds to manuscript time t+1.
A t will later be v_t D(z^t,X^(t+1)), with the initial value handled separately. -/
theorem weighted_distance_telescope (w A : ℕ → ℝ) (T : ℕ) :
    (∑ t ∈ Finset.range (T + 1), (w t * A t - w t * A (t + 1))) =
      w 0 * A 0 + (∑ t ∈ Finset.range T, (w (t + 1) - w t) * A (t + 1)) -
        w T * A (T + 1) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

theorem weighted_distance_potential_nonpos (w A : ℕ → ℝ) (T : ℕ)
    (hw : Antitone w) (hA : ∀ t, 0 ≤ A t) :
    (∑ t ∈ Finset.range T, (w (t + 1) - w t) * A (t + 1)) ≤ 0 := by
  apply Finset.sum_nonpos
  intro t _
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hw (Nat.le_succ t))) (hA _)

/-- Reorders the triangular sum occurring when all barycentric bounds are substituted at once. -/
theorem triangular_sum_swap (b g : ℕ → ℝ) (T : ℕ) :
    (∑ i ∈ Finset.range T, b i * ∑ s ∈ Finset.range (i + 1), g s) =
      ∑ s ∈ Finset.range T, g s * ∑ i ∈ Finset.Ico s T, b i := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hsuffix (s : ℕ) (hs : s ∈ Finset.range T) :
        (∑ i ∈ Finset.Ico s (T + 1), b i) =
          (∑ i ∈ Finset.Ico s T, b i) + b T := by
      exact Finset.sum_Ico_succ_top (f := b) (Nat.le_of_lt (Finset.mem_range.mp hs))
    calc
      _ = (∑ i ∈ Finset.range T, b i * ∑ s ∈ Finset.range (i + 1), g s) +
          b T * ((∑ s ∈ Finset.range T, g s) + g T) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
      _ = (∑ s ∈ Finset.range T, g s * ∑ i ∈ Finset.Ico s T, b i) +
          b T * ((∑ s ∈ Finset.range T, g s) + g T) := by rw [ih]
      _ = (∑ s ∈ Finset.range T,
          g s * ((∑ i ∈ Finset.Ico s T, b i) + b T)) + g T * b T := by
        rw [mul_add]
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        ring
      _ = ∑ s ∈ Finset.range (T + 1),
          g s * ∑ i ∈ Finset.Ico s (T + 1), b i := by
        rw [Finset.sum_range_succ]
        congr 1
        · apply Finset.sum_congr rfl
          intro s hs
          rw [hsuffix s hs]
        · simp

/-- Iteration of the scalar convexity inequality along a barycentric reference recursion. -/
theorem barycentric_value_bound (v fx fz : ℕ → ℝ) (fy : ℝ)
    (hz0 : fz 0 = fy)
    (t : ℕ) (hstep : ∀ i ∈ Finset.range t, v (i + 1) * fz (i + 1) ≤
      (v (i + 1) - v i) * fx i + v i * fz i) :
    v t * fz t ≤ v 0 * fy +
      ∑ i ∈ Finset.range t, (v (i + 1) - v i) * fx i := by
  induction t with
  | zero => simp [hz0]
  | succ t ih =>
    have hi := ih (fun i hi => hstep i (Finset.mem_range.mpr
      ((Finset.mem_range.mp hi).trans (Nat.lt_succ_self t))))
    rw [Finset.sum_range_succ]
    linarith [hstep t (Finset.mem_range.mpr (Nat.lt_succ_self t))]

/-- Pure scalar cancellation underlying the terminal weighted-convexity reduction. -/
theorem terminal_objective_reduction (T : ℕ) (hT : 0 < T)
    (a b v fx fz : ℕ → ℝ) (fy C : ℝ)
    (hb : ∀ i ∈ Finset.range T, 0 ≤ b i)
    (hq : ∀ t, t ≤ T → v t * fz t ≤ v 0 * fy +
      ∑ s ∈ Finset.range t, (v (s + 1) - v s) * fx s)
    (ha : ∀ i ∈ Finset.range T, a i = b i * v (i + 1))
    (hy : v 0 * (∑ i ∈ Finset.range T, b i) = C)
    (hcancel : ∀ s ∈ Finset.range T,
      (v (s + 1) - v s) * (∑ i ∈ Finset.Ico s T, b i) =
        if s = 0 then 0 else a (s - 1))
    (hlast : a (T - 1) = C) :
    C * (fx T - fy) ≤
      ∑ i ∈ Finset.range T, a i * (fx (i + 1) - fz (i + 1)) := by
  have hqsum : (∑ i ∈ Finset.range T, b i * (v (i + 1) * fz (i + 1))) ≤
      ∑ i ∈ Finset.range T, b i *
        (v 0 * fy + ∑ s ∈ Finset.range (i + 1),
          (v (s + 1) - v s) * fx s) := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (hq (i + 1)
      (Nat.succ_le_iff.mpr (Finset.mem_range.mp hi))) (hb i hi)
  have hleft : (∑ i ∈ Finset.range T, b i * (v (i + 1) * fz (i + 1))) =
      ∑ i ∈ Finset.range T, a i * fz (i + 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [ha i hi]
    ring
  have hright : (∑ i ∈ Finset.range T, b i *
        (v 0 * fy + ∑ s ∈ Finset.range (i + 1),
          (v (s + 1) - v s) * fx s)) =
      C * fy + ∑ s ∈ Finset.range T,
        (if s = 0 then 0 else a (s - 1)) * fx s := by
    calc
      _ = (v 0 * (∑ i ∈ Finset.range T, b i)) * fy +
          ∑ i ∈ Finset.range T, b i * ∑ s ∈ Finset.range (i + 1),
            (v (s + 1) - v s) * fx s := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        ring
      _ = C * fy + ∑ s ∈ Finset.range T,
          ((v (s + 1) - v s) * fx s) * ∑ i ∈ Finset.Ico s T, b i := by
        rw [hy, triangular_sum_swap]
      _ = C * fy + ∑ s ∈ Finset.range T,
          (if s = 0 then 0 else a (s - 1)) * fx s := by
        congr 1
        apply Finset.sum_congr rfl
        intro s hs
        rw [mul_assoc, mul_comm (fx s), ← mul_assoc, hcancel s hs]
  rw [hleft, hright] at hqsum
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hT)
  rw [Finset.sum_range_succ] at hqsum ⊢
  rw [Finset.sum_range_succ'] at hqsum
  simp only [if_true, zero_mul, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at hqsum
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  simp only [Nat.succ_sub_one] at hlast
  rw [hlast] at hqsum ⊢
  simp only [add_zero] at hqsum
  simp only [Nat.succ_eq_add_one]
  nlinarith

end TimeUniformSGD
