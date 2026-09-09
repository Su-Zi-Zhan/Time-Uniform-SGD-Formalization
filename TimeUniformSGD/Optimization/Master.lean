import TimeUniformSGD.Optimization.Barycentric

/-! The deterministic terminal master inequality with explicit barycentric parameters. -/
namespace TimeUniformSGD

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The manuscript's deterministic master inequality, in zero-based local time.
The reference at index `i` is `z^{i}` and the update at index `i` produces `X^{i+1}`. -/
theorem deterministic_master_inequality {L : ℝ} (f : SmoothConvexObjective E L)
    (hL : 0 < L) (T : ℕ) (hT : 0 < T) (X Z q : ℕ → E)
    (η w v : ℕ → ℝ) (y : E) (C : ℝ)
    (hη : ∀ i ∈ Finset.range T, 0 < η i)
    (hsmall : ∀ i ∈ Finset.range T, η i ≤ 1 / (2 * L))
    (hw : ∀ i ∈ Finset.range T, 0 ≤ w i)
    (hv : ∀ i, i ≤ T → 0 < v i)
    (hvmono : ∀ i ∈ Finset.range T, v i ≤ v (i + 1))
    (hX : ∀ i ∈ Finset.range T,
      X (i + 1) = X i - η i • (gradient f.f (X i) + Z i))
    (hq0 : q 0 = y)
    (hq : ∀ i ∈ Finset.range T,
      q (i + 1) = (1 - v i / v (i + 1)) • X i + (v i / v (i + 1)) • q i)
    (hy : v 0 * (∑ i ∈ Finset.range T, w i * η i) = C)
    (hcancel : ∀ s ∈ Finset.range T,
      (v (s + 1) - v s) * (∑ i ∈ Finset.Ico s T, w i * η i) =
        if s = 0 then 0 else w (s - 1) * η (s - 1) * v s)
    (hlast : w (T - 1) * η (T - 1) * v T = C) :
    C * (f.f (X T) - f.f y) ≤
      w 0 * v 0 * sqDistance y (X 0) +
        (∑ i ∈ Finset.range T, w i * η i ^ 2 * v (i + 1) * ‖Z i‖ ^ 2) +
        (∑ i ∈ Finset.range T, w i * η i * v i * inner ℝ (Z i) (q i - X i)) +
        (∑ i ∈ Finset.range (T - 1),
          (w (i + 1) - w i) * v (i + 1) * sqDistance (q (i + 1)) (X (i + 1))) := by
  let a : ℕ → ℝ := fun i => w i * η i * v (i + 1)
  let b : ℕ → ℝ := fun i => w i * η i
  have hb (i : ℕ) (hi : i ∈ Finset.range T) : 0 ≤ b i :=
    mul_nonneg (hw i hi) (hη i hi).le
  have hrange (i : ℕ) (hi : i ∈ Finset.range T) :
      0 ≤ v i / v (i + 1) ∧ v i / v (i + 1) ≤ 1 := by
    have hiT : i < T := Finset.mem_range.mp hi
    have hvi := hv i (Nat.le_of_lt hiT)
    have hvis := hv (i + 1) (Nat.succ_le_iff.mpr hiT)
    exact ⟨div_nonneg hvi.le hvis.le, (div_le_one hvis).mpr (hvmono i hi)⟩
  have hvalueStep (i : ℕ) (hi : i ∈ Finset.range T) : v (i + 1) * f.f (q (i + 1)) ≤
      (v (i + 1) - v i) * f.f (X i) + v i * f.f (q i) := by
    have hiT := Finset.mem_range.mp hi
    have hc := f.convex.2 (Set.mem_univ (X i)) (Set.mem_univ (q i))
      (sub_nonneg.mpr (hrange i hi).2) (hrange i hi).1 (by ring)
    rw [← hq i hi] at hc
    have hvnext := hv (i + 1) (Nat.succ_le_iff.mpr hiT)
    have hm := mul_le_mul_of_nonneg_left hc hvnext.le
    simp only [smul_eq_mul] at hm
    field_simp [hvnext.ne'] at hm
    nlinarith
  have hqbound (t : ℕ) (ht : t ≤ T) : v t * f.f (q t) ≤ v 0 * f.f y +
      ∑ i ∈ Finset.range t, (v (i + 1) - v i) * f.f (X i) :=
    barycentric_value_bound v (fun i => f.f (X i)) (fun i => f.f (q i))
      (f.f y) (by rw [hq0]) t (fun i hi => hvalueStep i
        (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le ht)))
  have hobj : C * (f.f (X T) - f.f y) ≤
      ∑ i ∈ Finset.range T, a i * (f.f (X (i + 1)) - f.f (q (i + 1))) := by
    apply terminal_objective_reduction T hT a b v (fun i => f.f (X i))
      (fun i => f.f (q i)) (f.f y) C hb hqbound
    · intro i hi
      rfl
    · simpa only [b] using hy
    · intro s hs
      by_cases hs0 : s = 0
      · simp only [a, b, hs0, if_true]
        simpa only [hs0, if_true] using hcancel s hs
      · have hidx : s - 1 + 1 = s := by omega
        simpa only [a, b, hs0, if_false, hidx] using hcancel s hs
    · have hidx : T - 1 + 1 = T := by omega
      simpa only [a, hidx] using hlast
  let stepRhs : ℕ → ℝ := fun i =>
    w i * v i * sqDistance (q i) (X i) -
      w i * v (i + 1) * sqDistance (q (i + 1)) (X (i + 1)) +
    w i * η i ^ 2 * v (i + 1) * ‖Z i‖ ^ 2 +
    w i * η i * v i * inner ℝ (Z i) (q i - X i)
  have hstepSum : (∑ i ∈ Finset.range T,
      a i * (f.f (X (i + 1)) - f.f (q (i + 1)))) ≤
      ∑ i ∈ Finset.range T, stepRhs i := by
    apply Finset.sum_le_sum
    intro i hi
    have hs := barycentric_one_step f hL (X i) (Z i) (q i) (η i)
      (v i / v (i + 1)) (hη i hi) (hsmall i hi) (hrange i hi).1 (hrange i hi).2
    rw [← hX i hi, ← hq i hi] at hs
    have hai : 0 ≤ a i := mul_nonneg (hb i hi) (hv (i + 1)
      (Nat.succ_le_iff.mpr (Finset.mem_range.mp hi))).le
    have hm := mul_le_mul_of_nonneg_left hs hai
    have hηne := (hη i hi).ne'
    have hvne := (hv (i + 1)
      (Nat.succ_le_iff.mpr (Finset.mem_range.mp hi))).ne'
    refine hm.trans_eq ?_
    dsimp only [a, stepRhs]
    field_simp [hηne, hvne]
    ring
  have hdist : (∑ i ∈ Finset.range T,
      (w i * v i * sqDistance (q i) (X i) -
        w i * v (i + 1) * sqDistance (q (i + 1)) (X (i + 1)))) =
      w 0 * v 0 * sqDistance y (X 0) +
        ∑ i ∈ Finset.range (T - 1),
          (w (i + 1) - w i) * v (i + 1) * sqDistance (q (i + 1)) (X (i + 1)) -
        w (T - 1) * v T * sqDistance (q T) (X T) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hT)
    have ht := weighted_distance_telescope w
      (fun i => v i * sqDistance (q i) (X i)) n
    simp only [Nat.succ_sub_one]
    rw [← hq0]
    simpa only [mul_assoc] using ht
  have hfinalNonpos :
      -(w (T - 1) * v T * sqDistance (q T) (X T)) ≤ 0 := by
    have hwlast := hw (T - 1) (Finset.mem_range.mpr (Nat.sub_lt hT (by omega)))
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hwlast (hv T le_rfl).le)
      (by unfold sqDistance; positivity))
  dsimp only [stepRhs] at hstepSum
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hdist] at hstepSum
  have := hobj.trans hstepSum
  nlinarith

end TimeUniformSGD
