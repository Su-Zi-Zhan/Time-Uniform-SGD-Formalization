import TimeUniformSGD.Necessity.GaussianWitness
import TimeUniformSGD.Probability.AdaptedProcess

namespace TimeUniformSGD
set_option autoImplicit false
universe uE uΩ uSeed
open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable def fixedGaussianVariance (σ : ℝ) : ℝ≥0 :=
  NNReal.mk (gaussianVarianceFactor * σ^2) (mul_nonneg gaussianVarianceFactor_bounds.1.le (sq_nonneg σ))

theorem fixedGaussianVariance_pos {σ : ℝ} (hσ : 0 < σ) : 0 < fixedGaussianVariance σ := by
  change 0 < gaussianVarianceFactor * σ^2
  exact mul_pos gaussianVarianceFactor_bounds.1 (sq_pos_of_pos hσ)

/-- One instance, fixed before the schedule, time and epoch are supplied. -/
noncomputable def fixedGaussianInstance {L R σ : ℝ} (hL : 0 < L) (hR : 0 < R) (hσ : 0 < σ) :
    ProblemInstance.{uE,uΩ,uSeed} L R σ :=
  gaussianFlatInstance hσ (fixedGaussianVariance_pos hσ) le_rfl
    (show 0 < L/2 by positivity) (show L/2 ≤ L by linarith) hR
    (show |(0:ℝ)| ≤ R by simpa using hR.le)

noncomputable def fixedGaussianProcess (L R : ℝ) (η : Schedule) (t : ℕ) (ω : GaussianSample.{uΩ}) : ℝ :=
  flatIterate η (fun i => gaussianInnovation i ω) (L/2) R 0 t

theorem fixedGaussian_sgd {L R σ : ℝ} (hL : 0 < L) (hR : 0 < R) (hσ : 0 < σ)
    (η : Schedule) (t : ℕ) (ω : GaussianSample.{uΩ}) :
    sgd (fixedGaussianInstance.{uE,uΩ,uSeed} hL hR hσ) η t ω = ULift.up (fixedGaussianProcess L R η t ω) :=
  gaussianFlat_sgd _ _ _ _ _ _ _ η t ω

theorem fixedGaussianProcess_adapted {L R σ : ℝ} (hL : 0 < L) (hR : 0 < R) (hσ : 0 < σ)
    (η : Schedule) (t : ℕ) :
    Measurable[(fixedGaussianInstance.{uE,uΩ,uSeed} hL hR hσ).F t] (fixedGaussianProcess L R η t) := by
  have hh := (sgd_adapted (fixedGaussianInstance.{uE,uΩ,uSeed} hL hR hσ) η t)
  have he : (fun ω => (sgd (fixedGaussianInstance.{uE,uΩ,uSeed} hL hR hσ) η t ω).down) =
      fixedGaussianProcess L R η t := by ext ω; rw [fixedGaussian_sgd]
  rw [← he]
  exact measurable_down.comp hh

def fixedGaussianSuccess (L R : ℝ) (η : Schedule) (b : Boundary) : Set GaussianSample.{uΩ} :=
  {ω | ∀ n : ℕ+, fixedWitnessObjective L R (fixedGaussianProcess L R η n ω) ≤ b n}

theorem fixedGaussian_event_eq {L R σ : ℝ} (hL : 0 < L) (hR : 0 < R) (hσ : 0 < σ)
    (η : Schedule) (b : Boundary) :
    uniformEvent (fixedGaussianInstance.{uE,uΩ,uSeed} hL hR hσ) η b = fixedGaussianSuccess L R η b := by
  ext ω
  simp only [uniformEvent, fixedGaussianSuccess, Set.mem_setOf_eq, gap, fixedGaussian_sgd]
  apply forall_congr'
  intro n
  change flatObjective (L/2) R (fixedGaussianProcess L R η n ω) - flatObjective (L/2) R 0 ≤ b n ↔ _
  rw [flat_zero _ hR, sub_zero, ← fixedWitness_eq_flat]

theorem fixedGaussian_success_measure {L R σ α : ℝ} (hL : 0 < L) (hR : 0 < R) (hσ : 0 < σ)
    (η : Schedule) (b : Boundary) (hb : ValidBoundary.{uE,uΩ,uSeed} L R σ η α b) :
    ENNReal.ofReal (1-α) ≤ (gaussianSequenceMeasure.{uΩ} (fixedGaussianVariance σ))
      (fixedGaussianSuccess L R η b) := by
  have hh := hb.2 (fixedGaussianInstance.{uE,uΩ,uSeed} hL hR hσ)
  rwa [fixedGaussian_event_eq] at hh

theorem fixedGaussian_variance (σ : ℝ) (t : ℕ) :
    ProbabilityTheory.variance (gaussianInnovation.{uΩ} t) (gaussianSequenceMeasure (fixedGaussianVariance σ)) =
      gaussianVarianceFactor * σ^2 := by
  rw [(gaussianInnovation_law (fixedGaussianVariance σ) t).variance_eq, variance_id_gaussianReal]
  rfl

theorem fixedGaussian_exp_sq_exact {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : ℝ, Real.exp (x^2/σ^2) ∂gaussianReal 0 (fixedGaussianVariance σ)) = Real.exp 1 := by
  let v := fixedGaussianVariance σ
  have hv := fixedGaussianVariance_pos hσ
  have hc : 1/σ^2 < 1/(2*(v:ℝ)) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    change 2*(gaussianVarianceFactor*σ^2) < σ^2
    nlinarith only [mul_lt_mul_of_pos_right gaussianVarianceFactor_bounds.2 (sq_pos_of_pos hσ)]
  have hid : (fun x : ℝ => Real.exp (x^2/σ^2)) = fun x => Real.exp ((1/σ^2)*x^2) := by
    ext x; congr 1; ring
  rw [hid, gaussian_exp_sq_integral hv hc]
  have hd : 1-2*(v:ℝ)*(1/σ^2) = Real.exp (-2) := by
    dsimp only [v, fixedGaussianVariance, NNReal.coe_mk, gaussianVarianceFactor]
    field_simp
    <;> ring
  have he : Real.exp (-1)^2 = Real.exp (-2) := by rw [sq, ← Real.exp_add]; norm_num
  rw [hd, ← he, Real.sqrt_sq (Real.exp_pos (-1)).le, ← Real.exp_neg]
  norm_num

end TimeUniformSGD
