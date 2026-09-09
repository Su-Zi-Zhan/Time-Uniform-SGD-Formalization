import TimeUniformSGD.Optimization.SGD
import TimeUniformSGD.Basic.Separability
import TimeUniformSGD.Probability.DirectionalMGF
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

namespace TimeUniformSGD

open MeasureTheory
set_option autoImplicit false

variable {L R σ : ℝ} (P : ProblemInstance L R σ)

instance problem_secondCountable : SecondCountableTopology P.E :=
  ambient_secondCountable P.E P.ambient

theorem objective_gradient_continuous (hL : 0 ≤ L) : Continuous (gradient P.objective.f) := by
  have h : LipschitzWith (Real.toNNReal L) (gradient P.objective.f) :=
    LipschitzWith.of_dist_le_mul (fun x y => by
      simpa only [dist_eq_norm, Real.coe_toNNReal L hL] using P.objective.smooth x y)
  exact h.continuous

/-- x_t is measurable before the t-th query, not merely after observing its seed. -/
theorem sgd_adapted (η : Schedule) : Adapted P.F (sgd P η) := by
  intro t
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    exact (ih.mono (P.F.mono (Nat.le_succ t)) le_rfl).sub
      ((P.query_measurable t (sgd P η t) ih).const_smul (η t))

theorem sgd_stronglyAdapted (η : Schedule) : StronglyAdapted P.F (sgd P η) :=
  fun t => (sgd_adapted P η t).stronglyMeasurable

theorem oracleNoise_conditional (η : Schedule) (t : ℕ) :
    ConditionalNoise P.μ (P.F t) σ (oracleNoise P η t) :=
  P.noise t (sgd P η t) (sgd_adapted P η t)

theorem oracleNoise_directional_mgf (hσ : 0 < σ) (η : Schedule) (t : ℕ)
    (u : P.Ω → P.E) (hu : Measurable[P.F t] u) (lam : ℝ) :
    Integrable (fun ω => Real.exp (lam * inner ℝ (oracleNoise P η t ω) (u ω) -
      2 * σ ^ 2 * lam ^ 2 * ‖u ω‖ ^ 2)) P.μ ∧
    (∀ᵐ ω ∂P.μ, (P.μ[fun ω => Real.exp (lam * inner ℝ (oracleNoise P η t ω) (u ω) -
      2 * σ ^ 2 * lam ^ 2 * ‖u ω‖ ^ 2) | P.F t]) ω ≤ 1) :=
  conditional_directional_mgf_scaled (P.F.le t) hσ (oracleNoise_conditional P η t)
    hu.stronglyMeasurable lam

theorem oracleNoise_measurable (hL : 0 ≤ L) (η : Schedule) (t : ℕ) :
    Measurable[P.F (t + 1)] (oracleNoise P η t) :=
  (P.query_measurable t _ (sgd_adapted P η t)).sub
    (((objective_gradient_continuous P hL).measurable.comp (sgd_adapted P η t)).mono
      (P.F.mono (Nat.le_succ t)) le_rfl)

theorem directionalNoise_measurable (hL : 0 ≤ L) (η : Schedule) (t : ℕ)
    (u : P.Ω → P.E) (hu : Measurable[P.F t] u) :
    Measurable[P.F (t + 1)] (fun ω => inner ℝ (oracleNoise P η t ω) (u ω)) :=
  (oracleNoise_measurable P hL η t).inner (hu.mono (P.F.mono (Nat.le_succ t)) le_rfl)

theorem normNoise_exp_measurable (hL : 0 ≤ L) (η : Schedule) (t : ℕ) :
    Measurable[P.F (t + 1)] (fun ω => Real.exp (‖oracleNoise P η t ω‖ ^ 2 / σ ^ 2)) := by
  letI : MeasurableSpace P.Ω := P.F (t + 1)
  exact Real.measurable_exp.comp
    (((oracleNoise_measurable P hL η t).norm.pow_const 2).div_const (σ ^ 2))

def blockFiltration (m : ℕ) : Filtration ℕ P.measurableΩ where
  seq t := P.F (m + t)
  mono' := fun _ _ hij => P.F.mono (Nat.add_le_add_left hij m)
  le' := fun t => P.F.le (m + t)

@[simp] theorem blockFiltration_apply (m t : ℕ) : blockFiltration P m t = P.F (m + t) := rfl

/-- At local time t the state is measurable in F_(m+t). -/
theorem block_sgd_adapted (η : Schedule) (m : ℕ) :
    Adapted (blockFiltration P m) (fun t => sgd P η (m + t)) :=
  fun t => sgd_adapted P η (m + t)

/-- The t-th local noise is observed at local time t+1 and centered given local time t. -/
theorem block_noise_interface (hL : 0 ≤ L) (η : Schedule) (m t : ℕ) :
    Measurable[blockFiltration P m (t + 1)] (oracleNoise P η (m + t)) ∧
      ConditionalNoise P.μ (blockFiltration P m t) σ (oracleNoise P η (m + t)) := by
  constructor
  · change Measurable[P.F (m + (t + 1))] (oracleNoise P η (m + t))
    simpa only [Nat.add_assoc] using oracleNoise_measurable P hL η (m + t)
  · exact oracleNoise_conditional P η (m + t)

end TimeUniformSGD
