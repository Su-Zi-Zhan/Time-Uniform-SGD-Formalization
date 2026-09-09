import TimeUniformSGD.Probability.ExponentialSupermartingale
import TimeUniformSGD.Probability.Localization
import TimeUniformSGD.Probability.TerminalWeights

/-! The norm-square exponential process with the exact remaining-time terminal weights. -/
namespace TimeUniformSGD

open MeasureTheory ProbabilityTheory Filter
set_option autoImplicit false

variable {Ω E : Type*} {F mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {σ : ℝ} {Z : Ω → E}

/-- Conditional norm-square MGF after taking a deterministic fractional power in `[0,1]`. -/
theorem conditional_norm_fraction_mgf (hF : F ≤ mΩ) (hσ : 0 < σ)
    (hZ : ConditionalNoise μ F σ Z) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Integrable (fun ω => Real.exp (θ * (‖Z ω‖ ^ 2 / σ ^ 2 - 1))) μ ∧
      μ[fun ω => Real.exp (θ * (‖Z ω‖ ^ 2 / σ ^ 2 - 1)) | F] ≤ᵐ[μ]
        (fun _ => (1 : ℝ)) := by
  let Q := fun ω => Real.exp (‖Z ω‖ ^ 2 / σ ^ 2)
  let X := fun ω => Real.exp (‖Z ω‖ ^ 2 / σ ^ 2 - 1)
  let Y := fun ω => Real.exp (θ * (‖Z ω‖ ^ 2 / σ ^ 2 - 1))
  have hQeq : Q = fun ω => Real.exp (‖Z ω‖ ^ 2 / σ ^ 2) := rfl
  have hXeq : X = fun ω => Real.exp (-1) * Q ω := by
    funext ω
    dsimp only [X, Q]
    rw [← Real.exp_add]
    congr 1
    ring
  have hXeqS : X = Real.exp (-1) • Q := by
    rw [hXeq]
    rfl
  have hXI : Integrable X μ := by
    rw [hXeq]
    exact hZ.2.1.const_mul _
  have hXc : μ[X | F] ≤ᵐ[μ] (fun _ => (1 : ℝ)) := by
    have hs := condExp_smul (μ := μ) (Real.exp (-1)) Q F
    have hQ := hZ.2.2.2
    rw [hXeqS]
    filter_upwards [hs, hQ] with ω hsω hQω
    simp only [Pi.smul_apply, smul_eq_mul] at hsω
    rw [hsω]
    calc
      Real.exp (-1) * (μ[Q | F]) ω ≤ Real.exp (-1) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left hQω (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have hdomI : Integrable (fun ω => (1 - θ) + θ * X ω) μ :=
    (integrable_const (1 - θ)).add (hXI.const_mul θ)
  have hYmeas : AEStronglyMeasurable Y μ :=
    (show Continuous (fun z : E => Real.exp (θ * (‖z‖ ^ 2 / σ ^ 2 - 1))) by
      fun_prop).comp_aestronglyMeasurable hZ.1.aestronglyMeasurable
  have hYI : Integrable Y μ := hdomI.mono' hYmeas (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hd := exp_fraction_le θ (‖Z ω‖ ^ 2 / σ ^ 2 - 1) hθ0 hθ1
    simpa only [Y, X] using hd)
  refine ⟨hYI, ?_⟩
  have hmono := condExp_mono (m := F) hYI hdomI
    (Filter.Eventually.of_forall fun ω => by
      have hd := exp_fraction_le θ (‖Z ω‖ ^ 2 / σ ^ 2 - 1) hθ0 hθ1
      simpa only [Y, X] using hd)
  have hdomfun : (fun ω => (1 - θ) + θ * X ω) =
      (fun _ : Ω => (1 - θ : ℝ)) + (fun ω => θ * X ω) := by rfl
  rw [hdomfun] at hmono
  have hadd := condExp_add (integrable_const (1 - θ)) (hXI.const_mul θ) F
  have hmul := condExp_smul (μ := μ) θ X F
  have hbridge := condExp_congr_ae (μ := μ) (m := F)
    (Filter.Eventually.of_forall fun ω => by
      change θ * X ω = (θ • X) ω
      simp only [Pi.smul_apply, smul_eq_mul])
  filter_upwards [hmono, hadd, hmul, hbridge, hXc] with ω hm ha hs hb hx
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, condExp_const hF] at ha hs
  rw [ha, hb, hs] at hm
  exact hm.trans (by nlinarith)

variable {𝒢 : Filtration ℕ mΩ} {Zs : ℕ → Ω → E}

noncomputable def normExponentIncrement (T : ℕ) (σ : ℝ) (Zs : ℕ → Ω → E) :
    ℕ → Ω → ℝ := fun i ω =>
  if i < T then normTheta T i * (‖Zs i ω‖ ^ 2 / σ ^ 2 - 1) else 0

/-- The exact weighted norm-square exponent is conditionally at most its Ville boundary. -/
theorem norm_exponent_sum_conditional (hσ : 0 < σ)
    (hZm : ∀ i, StronglyMeasurable[𝒢 (i + 1)] (Zs i))
    (hZn : ∀ i, ConditionalNoise μ (𝒢 i) σ (Zs i))
    (T : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (fun _ => 1 - δ) ≤ᵐ[μ]
      μ[{ω | (∑ i ∈ Finset.range T,
          normTheta T i * (‖Zs i ω‖ ^ 2 / σ ^ 2 - 1)) ≤ Real.log (1 / δ)}.indicator
        (fun _ => (1 : ℝ)) | 𝒢 0] := by
  let A := normExponentIncrement T σ Zs
  let Y : ℕ → Ω → ℝ := fun i ω => Real.exp (A i ω)
  have hYm (i : ℕ) : StronglyMeasurable[𝒢 (i + 1)] (Y i) := by
    by_cases hi : i < T
    · simp only [Y, A, normExponentIncrement, if_pos hi]
      exact (show Continuous (fun z : E =>
        Real.exp (normTheta T i * (‖z‖ ^ 2 / σ ^ 2 - 1))) by fun_prop).comp_stronglyMeasurable
          (hZm i)
    · simp only [Y, A, normExponentIncrement, if_neg hi, Real.exp_zero]
      exact stronglyMeasurable_const
  have hYI (i : ℕ) : Integrable (Y i) μ := by
    by_cases hi : i < T
    · simpa only [Y, A, normExponentIncrement, if_pos hi] using
        (conditional_norm_fraction_mgf (𝒢.le i) hσ (hZn i)
          (normTheta_nonneg T i) (normTheta_le_one hi)).1
    · simp only [Y, A, normExponentIncrement, if_neg hi, Real.exp_zero]
      exact integrable_const 1
  have hYc (i : ℕ) : μ[Y i | 𝒢 i] ≤ᵐ[μ] (fun _ => (1 : ℝ)) := by
    by_cases hi : i < T
    · simpa only [Y, A, normExponentIncrement, if_pos hi] using
        (conditional_norm_fraction_mgf (𝒢.le i) hσ (hZn i)
          (normTheta_nonneg T i) (normTheta_le_one hi)).2
    · simp only [Y, A, normExponentIncrement, if_neg hi, Real.exp_zero,
        condExp_const (𝒢.le i) (1 : ℝ)]
      exact Filter.Eventually.of_forall (fun _ => le_rfl)
  let C : Set Ω := {ω | ∀ k ∈ Finset.range (T + 1),
    multiplicativeProcess Y k ω ≤ 1 / δ}
  let D : Set Ω := {ω | multiplicativeProcess Y T ω ≤ 1 / δ}
  have hrawMax := multiplicativeProcess_max_bound hYm
    (fun i ω => Real.exp_nonneg _) hYI hYc T (one_div_pos.mpr hδ0)
  have hCmeas : MeasurableSet C := by
    have heq : C = ⋂ k ∈ Finset.range (T + 1),
        {ω | multiplicativeProcess Y k ω ≤ 1 / δ} := by
      ext ω
      simp only [C, Set.mem_setOf_eq, Set.mem_iInter]
    rw [heq]
    exact (Finset.range (T + 1)).measurableSet_biInter fun k _ =>
      measurableSet_le
        ((multiplicativeProcess_stronglyAdapted hYm k).mono (𝒢.le k)).measurable
        measurable_const
  have hDmeas : MeasurableSet D :=
    measurableSet_le
      ((multiplicativeProcess_stronglyAdapted hYm T).mono (𝒢.le T)).measurable
      measurable_const
  have hCD : C ⊆ D := by
    intro ω hω
    exact hω T (Finset.mem_range.mpr (Nat.lt_succ_self T))
  have hmono := condExp_indicator_mono (μ := μ) (F := 𝒢 0) hCmeas hDmeas hCD
  have hraw : (fun _ => 1 - 1 / (1 / δ)) ≤ᵐ[μ]
      μ[D.indicator (fun _ => (1 : ℝ)) | 𝒢 0] := by
    filter_upwards [show (fun _ => 1 - 1 / (1 / δ)) ≤ᵐ[μ]
      μ[C.indicator (fun _ => (1 : ℝ)) | 𝒢 0] by simpa only [C] using hrawMax,
      hmono] with ω hm hm'
    exact hm.trans hm'
  have hright : 1 - 1 / (1 / δ) = 1 - δ := by field_simp
  rw [hright] at hraw
  have hset : {ω | (∑ i ∈ Finset.range T,
      normTheta T i * (‖Zs i ω‖ ^ 2 / σ ^ 2 - 1)) ≤ Real.log (1 / δ)} =
      {ω | multiplicativeProcess Y T ω ≤ 1 / δ} := by
    ext ω
    have hsum : (∑ i ∈ Finset.range T, A i ω) =
        ∑ i ∈ Finset.range T, normTheta T i * (‖Zs i ω‖ ^ 2 / σ ^ 2 - 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [A, normExponentIncrement, if_pos (Finset.mem_range.mp hi)]
    change (∑ i ∈ Finset.range T,
      normTheta T i * (‖Zs i ω‖ ^ 2 / σ ^ 2 - 1)) ≤ Real.log (1 / δ) ↔
        multiplicativeProcess Y T ω ≤ 1 / δ
    rw [show multiplicativeProcess Y T ω = Real.exp (∑ i ∈ Finset.range T, A i ω) by
      exact multiplicativeProcess_exp_sum A T ω, hsum]
    exact Real.le_log_iff_exp_le (one_div_pos.mpr hδ0)
  simpa only [D, hset] using hraw

def normMartingaleEvent (T : ℕ) (σ γ δ : ℝ) (Zs : ℕ → Ω → E) : Set Ω :=
  {ω | (∑ i ∈ Finset.range T, γ * normTheta T i * ‖Zs i ω‖ ^ 2) ≤
    2 * σ ^ 2 * γ * harmonic T + σ ^ 2 * γ * Real.log (1 / δ)}

theorem normMartingaleEvent_measurable
    (hZm : ∀ i, StronglyMeasurable[𝒢 (i + 1)] (Zs i))
    (T : ℕ) (σ γ δ : ℝ) : MeasurableSet (normMartingaleEvent T σ γ δ Zs) := by
  apply measurableSet_le
  · exact (Finset.stronglyMeasurable_fun_sum _ fun i _ =>
      (show Continuous (fun z : E => γ * normTheta T i * ‖z‖ ^ 2) by
        fun_prop).comp_stronglyMeasurable ((hZm i).mono (𝒢.le (i + 1)))).measurable
  · exact measurable_const

/-- Formal counterpart of `lem:norm-martingale`, in the stronger conditional-at-block-start form. -/
theorem norm_martingale_conditional (hσ : 0 < σ) {γ : ℝ} (hγ : 0 < γ)
    (hZm : ∀ i, StronglyMeasurable[𝒢 (i + 1)] (Zs i))
    (hZn : ∀ i, ConditionalNoise μ (𝒢 i) σ (Zs i))
    {T : ℕ} (hT : 0 < T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (fun _ => 1 - δ) ≤ᵐ[μ]
      μ[(normMartingaleEvent T σ γ δ Zs).indicator (fun _ => (1 : ℝ)) | 𝒢 0] := by
  let A : Set Ω := {ω | (∑ i ∈ Finset.range T,
    normTheta T i * (‖Zs i ω‖ ^ 2 / σ ^ 2 - 1)) ≤ Real.log (1 / δ)}
  let B : Set Ω := normMartingaleEvent T σ γ δ Zs
  have hraw := norm_exponent_sum_conditional hσ hZm hZn T hδ0 hδ1
  have htermMeas (i : ℕ) : StronglyMeasurable (fun ω => ‖Zs i ω‖ ^ 2) :=
    (show Continuous (fun z : E => ‖z‖ ^ 2) by fun_prop).comp_stronglyMeasurable
      ((hZm i).mono (𝒢.le (i + 1)))
  have hAfun : StronglyMeasurable (fun ω => ∑ i ∈ Finset.range T,
      normTheta T i * (‖Zs i ω‖ ^ 2 / σ ^ 2 - 1)) :=
    Finset.stronglyMeasurable_fun_sum _ (fun i _ =>
      (show Continuous (fun q : ℝ => normTheta T i * (q / σ ^ 2 - 1)) by
        fun_prop).comp_stronglyMeasurable (htermMeas i))
  have hBfun : StronglyMeasurable (fun ω => ∑ i ∈ Finset.range T,
      γ * normTheta T i * ‖Zs i ω‖ ^ 2) :=
    Finset.stronglyMeasurable_fun_sum _ (fun i _ =>
      (show Continuous (fun q : ℝ => γ * normTheta T i * q) by
        fun_prop).comp_stronglyMeasurable (htermMeas i))
  have hAmeas : MeasurableSet A :=
    measurableSet_le hAfun.measurable measurable_const
  have hBmeas : MeasurableSet B := by
    exact measurableSet_le hBfun.measurable measurable_const
  have hAB : A ⊆ B := by
    intro ω hω
    change (∑ i ∈ Finset.range T,
      normTheta T i * (‖Zs i ω‖ ^ 2 / σ ^ 2 - 1)) ≤ Real.log (1 / δ) at hω
    change (∑ i ∈ Finset.range T, γ * normTheta T i * ‖Zs i ω‖ ^ 2) ≤
      2 * σ ^ 2 * γ * harmonic T + σ ^ 2 * γ * Real.log (1 / δ)
    have hid : (∑ i ∈ Finset.range T, γ * normTheta T i * ‖Zs i ω‖ ^ 2) =
        σ ^ 2 * γ * ((∑ i ∈ Finset.range T,
          normTheta T i * (‖Zs i ω‖ ^ 2 / σ ^ 2 - 1)) +
            ∑ i ∈ Finset.range T, normTheta T i) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      field_simp [hσ.ne']
      ring
    rw [hid]
    have hsum := sum_normTheta_le_harmonic T
    have hcomb : (∑ i ∈ Finset.range T,
        normTheta T i * (‖Zs i ω‖ ^ 2 / σ ^ 2 - 1)) +
          ∑ i ∈ Finset.range T, normTheta T i ≤
        Real.log (1 / δ) + 2 * harmonic T := add_le_add hω hsum
    have hmul := mul_le_mul_of_nonneg_left hcomb
      (mul_nonneg (sq_nonneg σ) hγ.le)
    nlinarith
  have hmono := condExp_indicator_mono (μ := μ) (F := 𝒢 0) hAmeas hBmeas hAB
  filter_upwards [hraw, hmono] with ω hr hm
  exact hr.trans hm

/-- Frozen exact statement for the norm martingale node. -/
def NormMartingaleStatement : Prop :=
  ∀ (Ω E : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω),
    @IsProbabilityMeasure Ω mΩ μ →
    ∀ [NormedAddCommGroup E] [NormedSpace ℝ E] (𝒢 : Filtration ℕ mΩ)
      (σ γ : ℝ) (Zs : ℕ → Ω → E),
      0 < σ → 0 < γ →
      (∀ i, StronglyMeasurable[𝒢 (i + 1)] (Zs i)) →
      (∀ i, ConditionalNoise μ (𝒢 i) σ (Zs i)) →
      ∀ T : ℕ, 0 < T → ∀ δ : ℝ, 0 < δ → δ < 1 →
        (fun _ => 1 - δ) ≤ᵐ[μ]
          μ[(normMartingaleEvent T σ γ δ Zs).indicator (fun _ => (1 : ℝ)) | 𝒢 0]

theorem normMartingale_proved : NormMartingaleStatement := by
  intro Ω E mΩ μ hμ _ _ 𝒢 σ γ Zs hσ hγ hZm hZn T hT δ hδ0 hδ1
  letI : IsProbabilityMeasure μ := hμ
  exact norm_martingale_conditional hσ hγ hZm hZn hT hδ0 hδ1

end TimeUniformSGD
