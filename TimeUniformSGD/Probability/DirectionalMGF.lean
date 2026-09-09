import TimeUniformSGD.Probability.ConditionalNoise
import TimeUniformSGD.Probability.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! Direct compensated conditional MGF on unrestricted probability spaces.
The predictable direction may be unbounded. Damping the linear and remainder coefficients makes
the conditional pull-out terms integrable without imposing a bound on that direction. -/
namespace TimeUniformSGD

open MeasureTheory
set_option autoImplicit false

variable {Ω E : Type*} {F mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {σ : ℝ} {Z u : Ω → E}

omit [IsProbabilityMeasure μ] [CompleteSpace E] in
theorem compensated_directional_integrable (hF : F ≤ mΩ) (hσ : 0 < σ)
    (hZ : ConditionalNoise μ F σ Z) (hu : StronglyMeasurable[F] u) :
    Integrable (fun ω => Real.exp (inner ℝ (u ω) (Z ω) - 2 * σ ^ 2 * ‖u ω‖ ^ 2)) μ := by
  have hx := (innerSL ℝ).aestronglyMeasurable_comp₂
    (hu.mono hF).aestronglyMeasurable hZ.1.aestronglyMeasurable
  have hs : StronglyMeasurable[F] (fun ω => 2 * σ ^ 2 * ‖u ω‖ ^ 2) :=
    (show Continuous (fun x : E => 2 * σ ^ 2 * ‖x‖ ^ 2) by fun_prop).comp_stronglyMeasurable hu
  apply hZ.2.1.mono' (Real.continuous_exp.comp_aestronglyMeasurable
    (hx.sub (hs.mono hF).aestronglyMeasurable))
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact compensated_exp_domination σ hσ (u ω) (Z ω)

/-- Exact compensated directional bound; no standard-Borel assumption on Ω, and no direction bound. -/
theorem conditional_directional_mgf (hF : F ≤ mΩ) (hσ : 0 < σ)
    (hZ : ConditionalNoise μ F σ Z) (hu : StronglyMeasurable[F] u) :
    ∀ᵐ ω ∂μ, (μ[fun ω => Real.exp (inner ℝ (u ω) (Z ω) -
      2 * σ ^ 2 * ‖u ω‖ ^ 2) | F]) ω ≤ 1 := by
  let s := fun ω => σ ^ 2 * ‖u ω‖ ^ 2
  let A := fun ω => Real.exp (-(2 * s ω))
  let B := fun ω => s ω * Real.exp (-(3 * s ω / 2))
  let V := fun ω => A ω • u ω
  let N := fun ω => Real.exp (‖Z ω‖ ^ 2 / σ ^ 2) - 1
  let X := fun ω => Real.exp (inner ℝ (u ω) (Z ω) - 2 * σ ^ 2 * ‖u ω‖ ^ 2)
  have hs (ω) : 0 ≤ s ω := by dsimp [s]; positivity
  have hsm : StronglyMeasurable[F] s :=
    (show Continuous (fun x : E => σ ^ 2 * ‖x‖ ^ 2) by fun_prop).comp_stronglyMeasurable hu
  have hAm : StronglyMeasurable[F] A :=
    (show Continuous (fun a : ℝ => Real.exp (-(2 * a))) by fun_prop).comp_stronglyMeasurable hsm
  have hBm : StronglyMeasurable[F] B :=
    (show Continuous (fun a : ℝ => a * Real.exp (-(3 * a / 2))) by fun_prop).comp_stronglyMeasurable hsm
  have hVm : StronglyMeasurable[F] V := hAm.smul hu
  have hAb (ω) : ‖A ω‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by norm_num) (hs ω)))
  have hBb (ω) : ‖B ω‖ ≤ 1 := by
    have h := damped_coefficient_bounds (s ω) (hs ω)
    simpa only [B, Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  have hBb0 (ω) : 0 ≤ B ω := (damped_coefficient_bounds (s ω) (hs ω)).1
  have hVb : ∀ᵐ ω ∂μ, ‖V ω‖ ≤ 1 / σ := by
    filter_upwards [] with ω
    simpa only [V, A, s, mul_assoc] using damped_direction_bound σ hσ (u ω)
  have hAI : Integrable A μ := (integrable_const (1 : ℝ)).mono'
    (hAm.mono hF).aestronglyMeasurable (Filter.Eventually.of_forall hAb)
  have hNI : Integrable N μ := hZ.2.1.sub (integrable_const 1)
  have hBNI : Integrable (fun ω => B ω * N ω) μ :=
    hNI.bdd_mul (hBm.mono hF).aestronglyMeasurable (Filter.Eventually.of_forall hBb)
  have hVI : Integrable (fun ω => inner ℝ (V ω) (Z ω)) μ :=
    (innerSL ℝ).integrable_of_bilin_of_bdd_left (1 / σ) (hVm.mono hF).aestronglyMeasurable hVb hZ.1
  have hXI : Integrable X μ := compensated_directional_integrable hF hσ hZ hu
  have hcmp := condExp_mono (m := F) hXI ((hAI.add hVI).add hBNI)
    (Filter.Eventually.of_forall (fun ω => by
      simpa only [X, A, B, V, N, s, mul_assoc, Pi.add_apply] using
        compensated_exp_remainder σ hσ (u ω) (Z ω)))
  have hAc : μ[A | F] = A := condExp_of_stronglyMeasurable hF hAm hAI
  have hVc := condExp_stronglyMeasurable_bilin_of_bound (innerSL ℝ) hF hVm hZ.1 (1 / σ) hVb
  have hBc := condExp_mul_of_stronglyMeasurable_left hBm hBNI hNI
  have hNc := condExp_sub hZ.2.1 (integrable_const (1 : ℝ)) F
  have hAdd := condExp_add (hAI.add hVI) hBNI F
  have hAdd' := condExp_add hAI hVI F
  filter_upwards [hcmp, hVc, hBc, hNc, hAdd, hAdd', hZ.2.2.1, hZ.2.2.2] with ω hc hv hb hn ha ha' hz he
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply] at hc hv hb hn ha ha'
  have hn' : (μ[N | F]) ω ≤ Real.exp 1 - 1 := by
    simp only [condExp_const hF (1 : ℝ)] at hn
    change (μ[N | F]) ω = _ at hn
    exact hn.le.trans (sub_le_sub_right he 1)
  have hv' : (μ[fun ω => inner ℝ (V ω) (Z ω) | F]) ω = 0 := by
    change (μ[fun ω => inner ℝ (V ω) (Z ω) | F]) ω = inner ℝ (V ω) (μ[Z | F] ω) at hv
    simpa only [hz, inner_zero_right] using hv
  have hfinal := compensated_coefficient_bound (s ω) (hs ω)
  change (μ[fun ω => B ω * N ω | F]) ω = B ω * (μ[N | F]) ω at hb
  rw [ha, ha', hAc, hv', hb] at hc
  have hb' := mul_le_mul_of_nonneg_left hn' (hBb0 ω)
  change (μ[X | F]) ω ≤ 1
  dsimp only [A, B] at hc hb'
  linarith

/-- Manuscript parameterization, with integrability stated alongside the conditional inequality. -/
theorem conditional_directional_mgf_scaled (hF : F ≤ mΩ) (hσ : 0 < σ)
    (hZ : ConditionalNoise μ F σ Z) (hu : StronglyMeasurable[F] u) (lam : ℝ) :
    Integrable (fun ω => Real.exp (lam * inner ℝ (Z ω) (u ω) -
      2 * σ ^ 2 * lam ^ 2 * ‖u ω‖ ^ 2)) μ ∧
    (∀ᵐ ω ∂μ, (μ[fun ω => Real.exp (lam * inner ℝ (Z ω) (u ω) -
      2 * σ ^ 2 * lam ^ 2 * ‖u ω‖ ^ 2) | F]) ω ≤ 1) := by
  have hi := compensated_directional_integrable hF hσ hZ (hu.const_smul lam)
  have hb := conditional_directional_mgf hF hσ hZ (hu.const_smul lam)
  have heq : (fun ω => Real.exp (inner ℝ (lam • u ω) (Z ω) - 2 * σ ^ 2 * ‖lam • u ω‖ ^ 2)) =
      (fun ω => Real.exp (lam * inner ℝ (Z ω) (u ω) - 2 * σ ^ 2 * lam ^ 2 * ‖u ω‖ ^ 2)) := by
    funext ω
    congr 1
    simp only [inner_smul_left, conj_trivial, real_inner_comm (u ω), norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  exact ⟨heq ▸ hi, heq ▸ hb⟩

end TimeUniformSGD
