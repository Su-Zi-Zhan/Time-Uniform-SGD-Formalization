import TimeUniformSGD.Basic.Hilbert
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Function

namespace TimeUniformSGD

set_option autoImplicit false

universe uE

structure SmoothConvexObjective (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (L : ℝ) where
  f : E → ℝ
  convex : ConvexOn ℝ Set.univ f
  differentiable : Differentiable ℝ f
  smooth : ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖
noncomputable def sqDistance {E : Type*} [NormedAddCommGroup E] (a b : E) : ℝ := ‖a - b‖ ^ 2 / 2
def SmoothConvexInterpolationStatement : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : ℝ), AmbientAllowed E → 0 < L → ∀ (f : SmoothConvexObjective E L) (x u z : E),
      f.f u - f.f z ≤ inner ℝ (gradient f.f x) (u - z) + L / 2 * ‖u - x‖ ^ 2

def OneStepStatement : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : ℝ), AmbientAllowed E → 0 < L → ∀ (f : SmoothConvexObjective E L) (x ζ z : E) (η : ℝ),
      0 < η → η ≤ 1 / (2 * L) →
      let xplus := x - η • (gradient f.f x + ζ)
      f.f xplus - f.f z ≤ (sqDistance z x - sqDistance z xplus) / η +
        inner ℝ ζ (z - x) + η * ‖ζ‖ ^ 2

end TimeUniformSGD
