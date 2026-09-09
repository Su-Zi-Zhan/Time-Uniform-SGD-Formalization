import TimeUniformSGD.Optimization.Objective
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! The deterministic local geometry of Appendix B.1, on an arbitrary real Hilbert space. -/
namespace TimeUniformSGD

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {L : ℝ} (f : SmoothConvexObjective E L)

theorem hasDerivAt_objective_line (x d : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f.f (x + s • d))
      (inner ℝ (gradient f.f (x + t • d)) d) t := by
  simpa only [inner_gradient_left, one_smul, Function.comp_def, id_eq] using
    (f.differentiable (x + t • d)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const d).const_add x)

theorem objective_first_order (x z : E) :
    f.f x - f.f z ≤ inner ℝ (gradient f.f x) (x - z) := by
  have hc : ConvexOn ℝ Set.univ (fun t : ℝ => f.f (x + t • (z - x))) := by
    refine ⟨convex_univ, ?_⟩
    intro a _ b _ r s hr hs hrs
    have h := f.convex.2 (Set.mem_univ (x + a • (z - x)))
      (Set.mem_univ (x + b • (z - x))) hr hs hrs
    have he : r • (x + a • (z - x)) + s • (x + b • (z - x)) =
        x + (r * a + s * b) • (z - x) := by
      calc
        _ = (r + s) • x + (r * a + s * b) • (z - x) := by module
        _ = _ := by rw [hrs, one_smul]
    simpa only [he, smul_eq_mul] using h
  have h := hc.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    (by norm_num : (0 : ℝ) < 1) (hasDerivAt_objective_line f x (z - x) 0)
  simp only [slope_def_field, zero_smul, add_zero, one_smul, add_sub_cancel,
    sub_zero, div_one] at h
  have hi : inner ℝ (gradient f.f x) (x - z) =
      -inner ℝ (gradient f.f x) (z - x) := by rw [← inner_neg_right]; congr 1; abel
  linarith

theorem objective_smooth_upper (_hL : 0 ≤ L) (x u : E) :
    f.f u ≤ f.f x + inner ℝ (gradient f.f x) (u - x) + L / 2 * ‖u - x‖ ^ 2 := by
  let d := u - x
  let q := fun t : ℝ => f.f x + t * inner ℝ (gradient f.f x) d +
    (L / 2 * ‖d‖ ^ 2) * t ^ 2
  have hq (t : ℝ) : HasDerivAt q
      (inner ℝ (gradient f.f x) d + L * ‖d‖ ^ 2 * t) t := by
    convert! (((hasDerivAt_id t).mul_const (inner ℝ (gradient f.f x) d)).const_add (f.f x)).add
      (((hasDerivAt_id t).pow 2).const_mul (L / 2 * ‖d‖ ^ 2)) using 1
    simp only [id_eq]
    ring
  have hbound (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      inner ℝ (gradient f.f (x + t • d)) d ≤
        inner ℝ (gradient f.f x) d + L * ‖d‖ ^ 2 * t := by
    have hs := f.smooth (x + t • d) x
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at hs
    have hi := real_inner_le_norm (gradient f.f (x + t • d) - gradient f.f x) d
    rw [inner_sub_left] at hi
    have hm := mul_le_mul_of_nonneg_right hs (norm_nonneg d)
    nlinarith
  have hh := image_le_of_deriv_right_le_deriv_boundary
    (f := fun t : ℝ => f.f (x + t • d)) (f' := fun t => inner ℝ (gradient f.f (x + t • d)) d)
    (a := 0) (b := 1)
    (fun t _ => (hasDerivAt_objective_line f x d t).continuousAt.continuousWithinAt)
    (fun t _ => (hasDerivAt_objective_line f x d t).hasDerivWithinAt)
    (B := q) (B' := fun t => inner ℝ (gradient f.f x) d + L * ‖d‖ ^ 2 * t)
    (by simp [q])
    (fun t _ => (hq t).continuousAt.continuousWithinAt)
    (fun t _ => (hq t).hasDerivWithinAt) hbound
    (show (1 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
  simpa [q, d] using hh

theorem smooth_convex_interpolation (hL : 0 ≤ L) (x u z : E) :
    f.f u - f.f z ≤ inner ℝ (gradient f.f x) (u - z) + L / 2 * ‖u - x‖ ^ 2 := by
  have hs := objective_smooth_upper f hL x u
  have hc := objective_first_order f x z
  have hi : inner ℝ (gradient f.f x) (u - z) =
      inner ℝ (gradient f.f x) (u - x) + inner ℝ (gradient f.f x) (x - z) := by
    rw [← inner_add_right]; congr 1; abel
  linarith

theorem smoothConvexInterpolation_proved : SmoothConvexInterpolationStatement := by
  intro E _ _ _ L _ hL f x u z
  exact smooth_convex_interpolation f hL.le x u z

end TimeUniformSGD
