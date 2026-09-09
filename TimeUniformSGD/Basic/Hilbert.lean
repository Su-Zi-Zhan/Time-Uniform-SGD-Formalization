import Mathlib.Analysis.InnerProductSpace.l2Space

namespace TimeUniformSGD

set_option autoImplicit false

universe uE

def AmbientAllowed (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  (∃ d : ℕ+, Nonempty (E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d : ℕ)))) ∨
    Nonempty (E ≃ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 2)

end TimeUniformSGD
