import TimeUniformSGD.Probability.NormMartingale

/-! Predictable-direction exponential process and absorption by the negative terminal potential. -/
namespace TimeUniformSGD

open MeasureTheory ProbabilityTheory Filter
set_option autoImplicit false

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {𝒢 : Filtration ℕ mΩ} {σ γ : ℝ} {Zs ds : ℕ → Ω → E}

noncomputable def directionLambda (σ γ : ℝ) : ℝ := 1 / (8 * σ ^ 2 * γ)

noncomputable def directionExponentIncrement (T : ℕ) (σ γ : ℝ)
    (Zs ds : ℕ → Ω → E) : ℕ → Ω → ℝ := fun i ω =>
  if i < T then
    directionLambda σ γ * inner ℝ (Zs i ω) (directionCoeff T i • ds i ω) -
      2 * σ ^ 2 * directionLambda σ γ ^ 2 * ‖directionCoeff T i • ds i ω‖ ^ 2
  else 0

def innerMartingaleEvent (T : ℕ) (σ γ δ : ℝ) (Zs ds : ℕ → Ω → E) : Set Ω :=
  {ω | (∑ i ∈ Finset.range T,
      directionCoeff T i * inner ℝ (Zs i ω) (ds i ω)) -
        (∑ i ∈ Finset.range T, if i = 0 then 0
          else terminalPrevV T i / (2 * γ) * ‖ds i ω‖ ^ 2) ≤
      ‖ds 0 ω‖ ^ 2 / (γ * ((T : ℝ) + 1) ^ 2) +
        8 * σ ^ 2 * γ * Real.log (1 / δ)}

theorem innerMartingaleEvent_measurable
    (hZm : ∀ i, StronglyMeasurable[𝒢 (i + 1)] (Zs i))
    (hdm : ∀ i, StronglyMeasurable[𝒢 i] (ds i))
    (T : ℕ) (σ γ δ : ℝ) : MeasurableSet (innerMartingaleEvent T σ γ δ Zs ds) := by
  have hpair (i : ℕ) : StronglyMeasurable (fun ω => (Zs i ω, ds i ω)) :=
    ((hZm i).mono (𝒢.le (i + 1))).prodMk ((hdm i).mono (𝒢.le i))
  have hS : StronglyMeasurable (fun ω =>
      ∑ i ∈ Finset.range T, directionCoeff T i * inner ℝ (Zs i ω) (ds i ω)) :=
    Finset.stronglyMeasurable_fun_sum _ (fun i _ =>
      (show Continuous (fun p : E × E => directionCoeff T i * inner ℝ p.1 p.2) by
        fun_prop).comp_stronglyMeasurable (hpair i))
  have hP : StronglyMeasurable (fun ω =>
      ∑ i ∈ Finset.range T, if i = 0 then 0
        else terminalPrevV T i / (2 * γ) * ‖ds i ω‖ ^ 2) :=
    Finset.stronglyMeasurable_fun_sum _ (fun i _ => by
      by_cases hi : i = 0
      · simp only [if_pos hi]
        exact stronglyMeasurable_const
      · simp only [if_neg hi]
        exact (show Continuous (fun d : E => terminalPrevV T i / (2 * γ) * ‖d‖ ^ 2) by
          fun_prop).comp_stronglyMeasurable ((hdm i).mono (𝒢.le i)))
  have hR : StronglyMeasurable (fun ω =>
      ‖ds 0 ω‖ ^ 2 / (γ * ((T : ℝ) + 1) ^ 2) +
        8 * σ ^ 2 * γ * Real.log (1 / δ)) :=
    (show Continuous (fun d : E => ‖d‖ ^ 2 / (γ * ((T : ℝ) + 1) ^ 2) +
      8 * σ ^ 2 * γ * Real.log (1 / δ)) by fun_prop).comp_stronglyMeasurable
        ((hdm 0).mono (𝒢.le 0))
  exact measurableSet_le (hS.sub hP).measurable hR.measurable

/-- Directional exponential sum with the actual random predictable direction. -/
theorem direction_exponent_sum_conditional (hσ : 0 < σ) (hγ : 0 < γ)
    (hZm : ∀ i, StronglyMeasurable[𝒢 (i + 1)] (Zs i))
    (hZn : ∀ i, ConditionalNoise μ (𝒢 i) σ (Zs i))
    (hdm : ∀ i, StronglyMeasurable[𝒢 i] (ds i))
    (T : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (fun _ => 1 - δ) ≤ᵐ[μ]
      μ[{ω | (∑ i ∈ Finset.range T, (
          directionLambda σ γ * inner ℝ (Zs i ω) (directionCoeff T i • ds i ω) -
            2 * σ ^ 2 * directionLambda σ γ ^ 2 *
              ‖directionCoeff T i • ds i ω‖ ^ 2)) ≤ Real.log (1 / δ)}.indicator
        (fun _ => (1 : ℝ)) | 𝒢 0] := by
  let A := directionExponentIncrement T σ γ Zs ds
  let Y : ℕ → Ω → ℝ := fun i ω => Real.exp (A i ω)
  have hYm (i : ℕ) : StronglyMeasurable[𝒢 (i + 1)] (Y i) := by
    by_cases hi : i < T
    · simp only [Y, A, directionExponentIncrement, if_pos hi]
      have hdm' := (hdm i).mono (𝒢.mono (Nat.le_succ i))
      exact (show Continuous (fun p : E × E =>
        Real.exp (directionLambda σ γ * inner ℝ p.1 (directionCoeff T i • p.2) -
          2 * σ ^ 2 * directionLambda σ γ ^ 2 * ‖directionCoeff T i • p.2‖ ^ 2)) by
            fun_prop).comp_stronglyMeasurable ((hZm i).prodMk hdm')
    · simp only [Y, A, directionExponentIncrement, if_neg hi, Real.exp_zero]
      exact stronglyMeasurable_const
  have hu (i : ℕ) : StronglyMeasurable[𝒢 i]
      (fun ω => directionCoeff T i • ds i ω) := by
    exact (show Continuous (fun d : E => directionCoeff T i • d) by
      fun_prop).comp_stronglyMeasurable (hdm i)
  have hone (i : ℕ) := conditional_directional_mgf_scaled (u := fun ω =>
      directionCoeff T i • ds i ω) (𝒢.le i) hσ (hZn i) (hu i) (directionLambda σ γ)
  have hYI (i : ℕ) : Integrable (Y i) μ := by
    by_cases hi : i < T
    · simpa only [Y, A, directionExponentIncrement, if_pos hi] using (hone i).1
    · simp only [Y, A, directionExponentIncrement, if_neg hi, Real.exp_zero]
      exact integrable_const 1
  have hYc (i : ℕ) : μ[Y i | 𝒢 i] ≤ᵐ[μ] (fun _ => (1 : ℝ)) := by
    by_cases hi : i < T
    · simp only [Y, A, directionExponentIncrement, if_pos hi]
      exact (hone i).2
    · simp only [Y, A, directionExponentIncrement, if_neg hi, Real.exp_zero,
        condExp_const (𝒢.le i) (1 : ℝ)]
      exact Filter.Eventually.of_forall (fun _ => le_rfl)
  have hraw := multiplicativeProcess_terminal_bound hYm
    (fun i ω => Real.exp_nonneg _) hYI hYc T (one_div_pos.mpr hδ0)
  have hright : 1 - 1 / (1 / δ) = 1 - δ := by field_simp
  rw [hright] at hraw
  have hset : {ω | (∑ i ∈ Finset.range T, (
      directionLambda σ γ * inner ℝ (Zs i ω) (directionCoeff T i • ds i ω) -
        2 * σ ^ 2 * directionLambda σ γ ^ 2 *
          ‖directionCoeff T i • ds i ω‖ ^ 2)) ≤ Real.log (1 / δ)} =
      {ω | multiplicativeProcess Y T ω ≤ 1 / δ} := by
    ext ω
    have hsum : (∑ i ∈ Finset.range T, A i ω) =
        ∑ i ∈ Finset.range T, (
          directionLambda σ γ * inner ℝ (Zs i ω) (directionCoeff T i • ds i ω) -
            2 * σ ^ 2 * directionLambda σ γ ^ 2 *
              ‖directionCoeff T i • ds i ω‖ ^ 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [A, directionExponentIncrement, if_pos (Finset.mem_range.mp hi)]
    change (∑ i ∈ Finset.range T, (
      directionLambda σ γ * inner ℝ (Zs i ω) (directionCoeff T i • ds i ω) -
        2 * σ ^ 2 * directionLambda σ γ ^ 2 *
          ‖directionCoeff T i • ds i ω‖ ^ 2)) ≤ Real.log (1 / δ) ↔
            multiplicativeProcess Y T ω ≤ 1 / δ
    rw [show multiplicativeProcess Y T ω = Real.exp (∑ i ∈ Finset.range T, A i ω) by
      exact multiplicativeProcess_exp_sum A T ω, hsum]
    exact Real.le_log_iff_exp_le (one_div_pos.mpr hδ0)
  simpa only [hset] using hraw

/-- Formal counterpart of `lem:inner-product-martingale`, conditional at the block start. -/
theorem inner_product_martingale_conditional (hσ : 0 < σ) (hγ : 0 < γ)
    (hZm : ∀ i, StronglyMeasurable[𝒢 (i + 1)] (Zs i))
    (hZn : ∀ i, ConditionalNoise μ (𝒢 i) σ (Zs i))
    (hdm : ∀ i, StronglyMeasurable[𝒢 i] (ds i))
    {T : ℕ} (hT : 0 < T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (fun _ => 1 - δ) ≤ᵐ[μ]
      μ[(innerMartingaleEvent T σ γ δ Zs ds).indicator (fun _ => (1 : ℝ)) | 𝒢 0] := by
  let A : Set Ω := {ω | (∑ i ∈ Finset.range T, (
    directionLambda σ γ * inner ℝ (Zs i ω) (directionCoeff T i • ds i ω) -
      2 * σ ^ 2 * directionLambda σ γ ^ 2 *
        ‖directionCoeff T i • ds i ω‖ ^ 2)) ≤ Real.log (1 / δ)}
  let B : Set Ω := innerMartingaleEvent T σ γ δ Zs ds
  have hraw := direction_exponent_sum_conditional hσ hγ hZm hZn hdm T hδ0 hδ1
  have hpairMeas (i : ℕ) : StronglyMeasurable (fun ω => (Zs i ω, ds i ω)) :=
    ((hZm i).mono (𝒢.le (i + 1))).prodMk ((hdm i).mono (𝒢.le i))
  have hAfun : StronglyMeasurable (fun ω => ∑ i ∈ Finset.range T, (
      directionLambda σ γ * inner ℝ (Zs i ω) (directionCoeff T i • ds i ω) -
        2 * σ ^ 2 * directionLambda σ γ ^ 2 *
          ‖directionCoeff T i • ds i ω‖ ^ 2)) :=
    Finset.stronglyMeasurable_fun_sum _ (fun i _ =>
      (show Continuous (fun p : E × E =>
        directionLambda σ γ * inner ℝ p.1 (directionCoeff T i • p.2) -
          2 * σ ^ 2 * directionLambda σ γ ^ 2 * ‖directionCoeff T i • p.2‖ ^ 2) by
            fun_prop).comp_stronglyMeasurable (hpairMeas i))
  have hSfun : StronglyMeasurable (fun ω =>
      ∑ i ∈ Finset.range T, directionCoeff T i * inner ℝ (Zs i ω) (ds i ω)) :=
    Finset.stronglyMeasurable_fun_sum _ (fun i _ =>
      (show Continuous (fun p : E × E =>
        directionCoeff T i * inner ℝ p.1 p.2) by fun_prop).comp_stronglyMeasurable
          (hpairMeas i))
  have hPfun : StronglyMeasurable (fun ω =>
      ∑ i ∈ Finset.range T, if i = 0 then 0
        else terminalPrevV T i / (2 * γ) * ‖ds i ω‖ ^ 2) :=
    Finset.stronglyMeasurable_fun_sum _ (fun i _ => by
      by_cases hi : i = 0
      · simp only [if_pos hi]
        exact stronglyMeasurable_const
      · simp only [if_neg hi]
        exact (show Continuous (fun d : E =>
          terminalPrevV T i / (2 * γ) * ‖d‖ ^ 2) by fun_prop).comp_stronglyMeasurable
            ((hdm i).mono (𝒢.le i)))
  have hRfun : StronglyMeasurable (fun ω =>
      ‖ds 0 ω‖ ^ 2 / (γ * ((T : ℝ) + 1) ^ 2) +
        8 * σ ^ 2 * γ * Real.log (1 / δ)) :=
    (show Continuous (fun d : E =>
      ‖d‖ ^ 2 / (γ * ((T : ℝ) + 1) ^ 2) +
        8 * σ ^ 2 * γ * Real.log (1 / δ)) by fun_prop).comp_stronglyMeasurable
          ((hdm 0).mono (𝒢.le 0))
  have hAmeas : MeasurableSet A := measurableSet_le hAfun.measurable measurable_const
  have hBmeas : MeasurableSet B := by
    exact measurableSet_le (hSfun.sub hPfun).measurable hRfun.measurable
  have hAB : A ⊆ B := by
    intro ω hω
    change (∑ i ∈ Finset.range T, (
      directionLambda σ γ * inner ℝ (Zs i ω) (directionCoeff T i • ds i ω) -
        2 * σ ^ 2 * directionLambda σ γ ^ 2 *
          ‖directionCoeff T i • ds i ω‖ ^ 2)) ≤ Real.log (1 / δ) at hω
    change (∑ i ∈ Finset.range T,
      directionCoeff T i * inner ℝ (Zs i ω) (ds i ω)) -
        (∑ i ∈ Finset.range T, if i = 0 then 0
          else terminalPrevV T i / (2 * γ) * ‖ds i ω‖ ^ 2) ≤
      ‖ds 0 ω‖ ^ 2 / (γ * ((T : ℝ) + 1) ^ 2) +
        8 * σ ^ 2 * γ * Real.log (1 / δ)
    let lam := directionLambda σ γ
    let S := ∑ i ∈ Finset.range T,
      directionCoeff T i * inner ℝ (Zs i ω) (ds i ω)
    let V := ∑ i ∈ Finset.range T,
      directionCoeff T i ^ 2 * ‖ds i ω‖ ^ 2
    let P := ∑ i ∈ Finset.range T, if i = 0 then 0
      else terminalPrevV T i / (2 * γ) * ‖ds i ω‖ ^ 2
    let I := ‖ds 0 ω‖ ^ 2 / (γ * ((T : ℝ) + 1) ^ 2)
    have hlam : 0 < lam := by unfold lam directionLambda; positivity
    have hexpand : (∑ i ∈ Finset.range T, (
        directionLambda σ γ * inner ℝ (Zs i ω) (directionCoeff T i • ds i ω) -
          2 * σ ^ 2 * directionLambda σ γ ^ 2 *
            ‖directionCoeff T i • ds i ω‖ ^ 2)) =
        lam * S - 2 * σ ^ 2 * lam ^ 2 * V := by
      calc
        _ = ∑ i ∈ Finset.range T, (
            lam * (directionCoeff T i * inner ℝ (Zs i ω) (ds i ω)) -
              2 * σ ^ 2 * lam ^ 2 *
                (directionCoeff T i ^ 2 * ‖ds i ω‖ ^ 2)) := by
          apply Finset.sum_congr rfl
          intro i hi
          simp only [lam, inner_smul_right, conj_trivial, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (directionCoeff_nonneg T i), mul_pow]
        _ = lam * S - 2 * σ ^ 2 * lam ^ 2 * V := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    rw [hexpand] at hω
    have hmain0 : S ≤ (2 * σ ^ 2 * lam ^ 2 * V + Real.log (1 / δ)) / lam :=
      (le_div_iff₀ hlam).mpr (by nlinarith)
    have hmain : S ≤ 2 * σ ^ 2 * lam * V + Real.log (1 / δ) / lam := by
      convert hmain0 using 1
      field_simp [hlam.ne']
    have hcoef : 2 * σ ^ 2 * lam = 1 / (4 * γ) := by
      unfold lam directionLambda
      field_simp [hσ.ne', hγ.ne']
      ring
    have hterm : ∀ i ∈ Finset.range T,
        2 * σ ^ 2 * lam * (directionCoeff T i ^ 2 * ‖ds i ω‖ ^ 2) -
            (if i = 0 then 0 else terminalPrevV T i / (2 * γ) * ‖ds i ω‖ ^ 2) ≤
          if i = 0 then I else 0 := by
      intro i hi
      by_cases hi0 : i = 0
      · subst i
        simp only [if_true]
        rw [hcoef, directionCoeff_zero hT]
        unfold I
        field_simp [hγ.ne']
        norm_num
      · have hipos : 0 < i := Nat.pos_of_ne_zero hi0
        have hiT : i < T := Finset.mem_range.mp hi
        have hk := directionCoeff_sq_le hipos hiT
        have hk' : 1 / (4 * γ) * directionCoeff T i ^ 2 ≤
            terminalPrevV T i / (2 * γ) := by
          calc
            _ ≤ 1 / (4 * γ) * (2 * terminalPrevV T i) :=
              mul_le_mul_of_nonneg_left hk (by positivity)
            _ = terminalPrevV T i / (2 * γ) := by
              field_simp [hγ.ne']
              ring
        have hkn := mul_le_mul_of_nonneg_right hk' (sq_nonneg ‖ds i ω‖)
        simp only [if_neg hi0]
        rw [hcoef]
        linarith
    have hsum := Finset.sum_le_sum (s := Finset.range T) hterm
    have hleft : (∑ i ∈ Finset.range T,
        (2 * σ ^ 2 * lam * (directionCoeff T i ^ 2 * ‖ds i ω‖ ^ 2) -
          (if i = 0 then 0 else terminalPrevV T i / (2 * γ) * ‖ds i ω‖ ^ 2))) =
        2 * σ ^ 2 * lam * V - P := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    have hright : (∑ i ∈ Finset.range T, if i = 0 then I else 0) = I := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b hb hne
        simp only [if_neg hne]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr hT)).elim
    rw [hleft, hright] at hsum
    have hfinal : S - P ≤ I + Real.log (1 / δ) / lam := by linarith
    have hlog : Real.log (1 / δ) / lam =
        8 * σ ^ 2 * γ * Real.log (1 / δ) := by
      unfold lam directionLambda
      field_simp [hσ.ne', hγ.ne']
    simpa only [S, P, I, hlog] using hfinal
  have hmono := condExp_indicator_mono (μ := μ) (F := 𝒢 0) hAmeas hBmeas hAB
  filter_upwards [hraw, hmono] with ω hr hm
  exact hr.trans hm

def InnerProductMartingaleStatement : Prop :=
  ∀ (Ω E : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω),
    @IsProbabilityMeasure Ω mΩ μ →
    ∀ [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (𝒢 : Filtration ℕ mΩ) (σ γ : ℝ) (Zs ds : ℕ → Ω → E),
      0 < σ → 0 < γ →
      (∀ i, StronglyMeasurable[𝒢 (i + 1)] (Zs i)) →
      (∀ i, ConditionalNoise μ (𝒢 i) σ (Zs i)) →
      (∀ i, StronglyMeasurable[𝒢 i] (ds i)) →
      ∀ T : ℕ, 0 < T → ∀ δ : ℝ, 0 < δ → δ < 1 →
        (fun _ => 1 - δ) ≤ᵐ[μ]
          μ[(innerMartingaleEvent T σ γ δ Zs ds).indicator (fun _ => (1 : ℝ)) | 𝒢 0]

theorem innerProductMartingale_proved : InnerProductMartingaleStatement := by
  intro Ω E mΩ μ hμ _ _ _ 𝒢 σ γ Zs ds hσ hγ hZm hZn hdm T hT δ hδ0 hδ1
  letI : IsProbabilityMeasure μ := hμ
  exact inner_product_martingale_conditional hσ hγ hZm hZn hdm hT hδ0 hδ1

end TimeUniformSGD
