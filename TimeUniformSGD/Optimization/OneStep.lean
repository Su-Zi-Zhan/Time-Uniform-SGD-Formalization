import TimeUniformSGD.Optimization.Interpolation

/-! Exact one-step inequality, with arbitrary vector perturbation and comparator. -/
namespace TimeUniformSGD

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sqDistance_update (z x v : E) (η : ℝ) :
    sqDistance z x - sqDistance z (x - η • v) =
      η * inner ℝ v (x - z) - η ^ 2 / 2 * ‖v‖ ^ 2 := by
  have he : z - (x - η • v) = (z - x) + η • v := by abel
  have hi : inner ℝ (z - x) v = -inner ℝ v (x - z) := by
    rw [real_inner_comm, ← inner_neg_right]; congr 1; abel
  simp only [sqDistance, he, norm_add_sq_real, inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, hi]
  ring

theorem one_step_inequality [CompleteSpace E] {L : ℝ} (f : SmoothConvexObjective E L) (hL : 0 < L)
    (x ζ z : E) (η : ℝ) (hη : 0 < η) (hsmall : η ≤ 1 / (2 * L)) :
    let xplus := x - η • (gradient f.f x + ζ)
    f.f xplus - f.f z ≤ (sqDistance z x - sqDistance z xplus) / η +
      inner ℝ ζ (z - x) + η * ‖ζ‖ ^ 2 := by
  dsimp only
  have hstep : L * η ≤ 1 / 2 := by
    have := (le_div_iff₀ (show 0 < 2 * L by positivity)).mp hsmall
    nlinarith
  have hg := smooth_convex_interpolation f hL.le x (x - η • (gradient f.f x + ζ)) z
  have hv : x - η • (gradient f.f x + ζ) - x = -(η • (gradient f.f x + ζ)) := by abel
  have hx : x - η • (gradient f.f x + ζ) - z =
      (x - z) - η • (gradient f.f x + ζ) := by abel
  simp only [hx, hv, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_sub_right, inner_smul_right, inner_add_right] at hg
  rw [sqDistance_update]
  have hdiv : (η * inner ℝ (gradient f.f x + ζ) (x - z) -
      η ^ 2 / 2 * ‖gradient f.f x + ζ‖ ^ 2) / η =
      inner ℝ (gradient f.f x + ζ) (x - z) - η / 2 * ‖gradient f.f x + ζ‖ ^ 2 := by
    field_simp [ne_of_gt hη]
  rw [hdiv, inner_add_left]
  have hz : inner ℝ ζ (z - x) = -inner ℝ ζ (x - z) := by
    rw [← inner_neg_right]; congr 1; abel
  rw [hz]
  have hcoef : L / 2 * η ^ 2 * ‖gradient f.f x + ζ‖ ^ 2 ≤
      η / 4 * ‖gradient f.f x + ζ‖ ^ 2 := by
    have hh : L / 2 * η ^ 2 ≤ η / 4 := by nlinarith
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  have hnonneg := sq_nonneg ‖gradient f.f x - ζ‖
  rw [norm_sub_sq_real] at hnonneg
  rw [norm_add_sq_real] at hg hcoef ⊢
  rw [real_inner_self_eq_norm_sq] at hg
  simp only [inner_sub_right]
  nlinarith [mul_nonneg hη.le hnonneg]

theorem oneStep_proved : OneStepStatement := by
  intro E _ _ _ L _ hL f x ζ z η hη hsmall
  exact one_step_inequality f hL x ζ z η hη hsmall

end TimeUniformSGD
