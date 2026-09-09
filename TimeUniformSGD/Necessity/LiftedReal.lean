import TimeUniformSGD.Necessity.FlatObjective
import TimeUniformSGD.Optimization.Objective
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

namespace TimeUniformSGD
set_option autoImplicit false
universe u

/-- The scalar witnesses inhabit the arbitrary ambient universe of the frozen model. -/
noncomputable instance liftedRealInner : InnerProductSpace ℝ (ULift.{u} ℝ) where
  inner x y := x.down * y.down
  norm_sq_eq_re_inner x := by change |x.down| ^ 2 = x.down * x.down; rw [sq_abs]; ring
  conj_inner_symm x y := by change y.down * x.down = x.down * y.down; ring
  add_left x y z := by change (x.down + y.down) * z.down = _; ring
  smul_left x y r := by change (r * x.down) * y.down = r * (x.down * y.down); ring

theorem liftedReal_ambient : AmbientAllowed (ULift.{u} ℝ) := by
  exact Or.inl ⟨1, ⟨(LinearIsometryEquiv.ulift ℝ ℝ).trans
    (OrthonormalBasis.singleton (Fin 1) ℝ).repr⟩⟩

theorem liftedReal_hasGradientAt {f : ℝ → ℝ} {d : ℝ} (x : ULift.{u} ℝ)
    (hd : HasDerivAt f d x.down) :
    HasGradientAt (fun y : ULift.{u} ℝ => f y.down) (ULift.up d) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hh := hd.hasFDerivAt.comp x (LinearIsometryEquiv.ulift ℝ ℝ).toContinuousLinearEquiv.hasFDerivAt
  convert hh using 1 <;> try rfl
  ext y
  change d * y.down = y.down * d
  ring

theorem liftedReal_gradient {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ULift.{u} ℝ) :
    gradient (fun y : ULift.{u} ℝ => f y.down) x = ULift.up (deriv f x.down) :=
  (liftedReal_hasGradientAt x (hf x.down).hasDerivAt).gradient

noncomputable def liftedFlatObjective {L lam a : ℝ} (hlam : 0 < lam)
    (hlamL : lam ≤ L) (ha : 0 < a) : SmoothConvexObjective (ULift.{u} ℝ) L where
  f x := flatObjective lam a x.down
  convex := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ c d hc hd hcd
    exact (flat_convex hlam ha).2 (Set.mem_univ _) (Set.mem_univ _) hc hd hcd
  differentiable x := (liftedReal_hasGradientAt x (flat_hasDerivAt lam ha x.down)).differentiableAt
  smooth x y := by
    have hf : Differentiable ℝ (flatObjective lam a) := fun z => (flat_hasDerivAt lam ha z).differentiableAt
    rw [liftedReal_gradient hf, liftedReal_gradient hf]
    change |deriv (flatObjective lam a) x.down - deriv (flatObjective lam a) y.down| ≤ L * |x.down-y.down|
    exact (flat_smooth hlam ha x.down y.down).trans (mul_le_mul_of_nonneg_right hlamL (abs_nonneg _))

end TimeUniformSGD
