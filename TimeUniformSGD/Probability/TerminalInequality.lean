import TimeUniformSGD.Optimization.Master
import TimeUniformSGD.Probability.InnerProductMartingale

/-! The exact terminal finite-block inequality and its deterministic specialization. -/
namespace TimeUniformSGD

open MeasureTheory ProbabilityTheory Filter
set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

noncomputable def terminalReference (T : ℕ) (X : ℕ → E) (y : E) : ℕ → E
  | 0 => y
  | i + 1 =>
      (1 - terminalPrevV T i / terminalPrevV T (i + 1)) • X i +
        (terminalPrevV T i / terminalPrevV T (i + 1)) • terminalReference T X y i

@[simp] theorem terminalReference_zero (T : ℕ) (X : ℕ → E) (y : E) :
    terminalReference T X y 0 = y := rfl

@[simp] theorem terminalReference_succ (T i : ℕ) (X : ℕ → E) (y : E) :
    terminalReference T X y (i + 1) =
      (1 - terminalPrevV T i / terminalPrevV T (i + 1)) • X i +
        (terminalPrevV T i / terminalPrevV T (i + 1)) • terminalReference T X y i := rfl

noncomputable def terminalDirection (T : ℕ) (X : ℕ → E) (y : E) : ℕ → E :=
  fun i => terminalReference T X y i - X i

/-- The deterministic master inequality after inserting the terminal weights from Appendix B.1. -/
theorem terminal_deterministic_bound {L : ℝ} (f : SmoothConvexObjective E L)
    (hL : 0 < L) {T : ℕ} (hT : 0 < T) (X Z : ℕ → E) (y : E)
    {γ : ℝ} (hγ : 0 < γ) (hsmall : γ ≤ 1 / (2 * L))
    (hX : ∀ i ∈ Finset.range T,
      X (i + 1) = X i - γ • (gradient f.f (X i) + Z i)) :
    f.f (X T) - f.f y ≤
      2 * sqDistance y (X 0) / (γ * ((T : ℝ) + 1)) +
        (∑ i ∈ Finset.range T, γ * normTheta T i * ‖Z i‖ ^ 2) +
        (∑ i ∈ Finset.range T,
          directionCoeff T i * inner ℝ (Z i) (terminalDirection T X y i)) -
        (∑ i ∈ Finset.range T, if i = 0 then 0 else
          terminalPrevV T i / (2 * γ) * ‖terminalDirection T X y i‖ ^ 2) := by
  let q := terminalReference T X y
  have hm := deterministic_master_inequality f hL T hT X Z q
    (fun _ => γ) (terminalWeight T) (terminalPrevV T) y γ
    (fun _ hi => hγ) (fun _ hi => hsmall)
    (fun i hi => terminalWeight_nonneg T i)
    (fun i hi => terminalPrevV_pos hT)
    (fun i hi => terminalPrevV_mono hT (Finset.mem_range.mp hi))
    hX rfl (fun i hi => rfl)
    (terminal_normalization_exact hT γ)
    (fun s hs => terminal_cancellation_exact hT hs γ)
    (terminal_last_exact hT γ)
  have hm0 : (f.f (X T) - f.f y) * γ ≤
      terminalWeight T 0 * terminalPrevV T 0 * sqDistance y (X 0) +
        (∑ i ∈ Finset.range T,
          terminalWeight T i * γ ^ 2 * terminalPrevV T (i + 1) * ‖Z i‖ ^ 2) +
        (∑ i ∈ Finset.range T,
          terminalWeight T i * γ * terminalPrevV T i *
            inner ℝ (Z i) (q i - X i)) +
        (∑ i ∈ Finset.range (T - 1),
          (terminalWeight T (i + 1) - terminalWeight T i) *
            terminalPrevV T (i + 1) *
              sqDistance (q (i + 1)) (X (i + 1))) := by
    nlinarith [hm]
  have hm' := (le_div_iff₀ hγ).mpr hm0
  have hinitial :
      terminalWeight T 0 * terminalPrevV T 0 * sqDistance y (X 0) / γ =
        2 * sqDistance y (X 0) / (γ * ((T : ℝ) + 1)) := by
    unfold terminalWeight terminalPrevV
    simp only [Nat.sub_zero, if_true]
    have hTc : (T : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hT)
    field_simp [hTc, hγ.ne']
  have hnorm :
      (∑ i ∈ Finset.range T,
        terminalWeight T i * γ ^ 2 * terminalPrevV T (i + 1) * ‖Z i‖ ^ 2) / γ =
      ∑ i ∈ Finset.range T, γ * normTheta T i * ‖Z i‖ ^ 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← terminalNormCoeff (Finset.mem_range.mp hi)]
    field_simp [hγ.ne']
    unfold terminalWeight
    ring
  have hdirection :
      (∑ i ∈ Finset.range T,
        terminalWeight T i * γ * terminalPrevV T i *
          inner ℝ (Z i) (q i - X i)) / γ =
      ∑ i ∈ Finset.range T,
        directionCoeff T i * inner ℝ (Z i) (terminalDirection T X y i) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    unfold directionCoeff terminalDirection q
    field_simp [hγ.ne']
    unfold terminalWeight
    ring
  have hpotential :
      (∑ i ∈ Finset.range (T - 1),
        (terminalWeight T (i + 1) - terminalWeight T i) *
          terminalPrevV T (i + 1) *
            sqDistance (q (i + 1)) (X (i + 1))) / γ =
      -(∑ i ∈ Finset.range T, if i = 0 then 0 else
          terminalPrevV T i / (2 * γ) * ‖terminalDirection T X y i‖ ^ 2) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hT)
    rw [Finset.sum_div, Finset.sum_range_succ']
    simp only [if_true, zero_add, add_zero, Nat.succ_sub_one, Nat.succ_ne_zero, if_false]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hiT : i < n + 1 := (Finset.mem_range.mp hi).trans (Nat.lt_succ_self n)
    rw [terminalWeight_succ (T := n + 1) (i := i) hiT]
    unfold terminalDirection q sqDistance
    field_simp [hγ.ne']
    ring
  rw [add_div, add_div, add_div, hinitial, hnorm, hdirection, hpotential] at hm'
  simpa only [q, sub_eq_add_neg] using hm'

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {𝒢 : Filtration ℕ mΩ}

theorem terminalReference_stronglyMeasurable (T : ℕ) (X : ℕ → Ω → E) (y : Ω → E)
    (hXm : ∀ i, StronglyMeasurable[𝒢 i] (X i))
    (hym : StronglyMeasurable[𝒢 0] y) :
    ∀ i, StronglyMeasurable[𝒢 i] (fun ω => terminalReference T (fun j => X j ω) (y ω) i) := by
  intro i
  induction i with
  | zero => simpa using hym
  | succ i ih =>
    have hlocal : StronglyMeasurable[𝒢 i] (fun ω =>
        terminalReference T (fun j => X j ω) (y ω) (i + 1)) := by
      simp only [terminalReference_succ]
      exact (show Continuous (fun p : E × E =>
          (1 - terminalPrevV T i / terminalPrevV T (i + 1)) • p.1 +
            (terminalPrevV T i / terminalPrevV T (i + 1)) • p.2) by
        fun_prop).comp_stronglyMeasurable ((hXm i).prodMk ih)
    exact hlocal.mono (𝒢.mono (Nat.le_succ i))

theorem terminalDirection_stronglyMeasurable (T : ℕ) (X : ℕ → Ω → E) (y : Ω → E)
    (hXm : ∀ i, StronglyMeasurable[𝒢 i] (X i))
    (hym : StronglyMeasurable[𝒢 0] y) :
    ∀ i, StronglyMeasurable[𝒢 i]
      (fun ω => terminalDirection T (fun j => X j ω) (y ω) i) := by
  intro i
  exact (terminalReference_stronglyMeasurable T X y hXm hym i).sub (hXm i)

def terminalInequalityEvent {L : ℝ} (f : SmoothConvexObjective E L)
    (T : ℕ) (σ γ δ : ℝ) (X : ℕ → Ω → E) (y : Ω → E) : Set Ω :=
  {ω | f.f (X T ω) - f.f (y ω) ≤
    4 * sqDistance (y ω) (X 0 ω) / (γ * (T : ℝ)) +
      6 * σ ^ 2 * γ * harmonic T + 9 * σ ^ 2 * γ * Real.log (1 / δ)}

theorem terminalInequalityEvent_measurable {L : ℝ} (f : SmoothConvexObjective E L)
    (T : ℕ) (σ γ δ : ℝ) (X : ℕ → Ω → E) (y : Ω → E)
    (hXm : ∀ i, StronglyMeasurable[𝒢 i] (X i))
    (hym : StronglyMeasurable[𝒢 0] y) :
    MeasurableSet (terminalInequalityEvent f T σ γ δ X y) := by
  have hXT := (hXm T).mono (𝒢.le T)
  have hy := hym.mono (𝒢.le 0)
  have hsq : StronglyMeasurable (fun ω => sqDistance (y ω) (X 0 ω)) := by
    unfold sqDistance
    exact (show Continuous (fun z : E => ‖z‖ ^ 2 / 2) by
      fun_prop).comp_stronglyMeasurable (hy.sub ((hXm 0).mono (𝒢.le 0)))
  apply measurableSet_le
  · exact ((f.differentiable.continuous.comp_stronglyMeasurable hXT).sub
      (f.differentiable.continuous.comp_stronglyMeasurable hy)).measurable
  · exact (show Continuous (fun q : ℝ =>
        4 * q / (γ * (T : ℝ)) +
          6 * σ ^ 2 * γ * harmonic T + 9 * σ ^ 2 * γ * Real.log (1 / δ)) by
      fun_prop).comp_stronglyMeasurable hsq |>.measurable

/-- Exact conditional terminal block bound, with the manuscript split `δ/9` and `8δ/9`. -/
theorem terminal_inequality_conditional {L : ℝ} (f : SmoothConvexObjective E L)
    (hL : 0 < L) {T : ℕ} (hT : 0 < T) {σ γ δ : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) (hsmall : γ ≤ 1 / (2 * L))
    (X Z : ℕ → Ω → E) (y : Ω → E)
    (hXm : ∀ i, StronglyMeasurable[𝒢 i] (X i))
    (hZm : ∀ i, StronglyMeasurable[𝒢 (i + 1)] (Z i))
    (hZn : ∀ i, ConditionalNoise μ (𝒢 i) σ (Z i))
    (hym : StronglyMeasurable[𝒢 0] y)
    (hX : ∀ i ∈ Finset.range T, ∀ ω,
      X (i + 1) ω = X i ω - γ • (gradient f.f (X i ω) + Z i ω))
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (fun _ => 1 - δ) ≤ᵐ[μ]
      μ[(terminalInequalityEvent f T σ γ δ X y).indicator (fun _ => (1 : ℝ)) | 𝒢 0] := by
  let d : ℕ → Ω → E := fun i ω => terminalDirection T (fun j => X j ω) (y ω) i
  let A := normMartingaleEvent T σ γ (δ / 9) Z
  let B := innerMartingaleEvent T σ γ (8 * δ / 9) Z d
  let C := terminalInequalityEvent f T σ γ δ X y
  have hdm : ∀ i, StronglyMeasurable[𝒢 i] (d i) :=
    terminalDirection_stronglyMeasurable T X y hXm hym
  have hδN0 : 0 < δ / 9 := by positivity
  have hδN1 : δ / 9 < 1 := by nlinarith
  have hδI0 : 0 < 8 * δ / 9 := by positivity
  have hδI1 : 8 * δ / 9 < 1 := by nlinarith
  have hPA := norm_martingale_conditional hσ hγ hZm hZn hT hδN0 hδN1
  have hPB := inner_product_martingale_conditional hσ hγ hZm hZn hdm hT hδI0 hδI1
  have hAmeas : MeasurableSet A := normMartingaleEvent_measurable hZm T σ γ (δ / 9)
  have hBmeas : MeasurableSet B :=
    innerMartingaleEvent_measurable hZm hdm T σ γ (8 * δ / 9)
  have hAB := conditional_indicator_inter_lower (μ := μ) (F := 𝒢 0) (𝒢.le 0)
    hAmeas hBmeas (1 - δ / 9) (1 - 8 * δ / 9) hPA hPB
  have hAB' : (fun _ => 1 - δ) ≤ᵐ[μ]
      μ[(A ∩ B).indicator (fun _ => (1 : ℝ)) | 𝒢 0] := by
    convert hAB using 1 <;> ring_nf
  have hCmeas : MeasurableSet C := terminalInequalityEvent_measurable f T σ γ δ X y hXm hym
  have hsubset : A ∩ B ⊆ C := by
    intro ω hω
    rcases hω with ⟨hAω, hBω⟩
    change (∑ i ∈ Finset.range T, γ * normTheta T i * ‖Z i ω‖ ^ 2) ≤
      2 * σ ^ 2 * γ * harmonic T + σ ^ 2 * γ * Real.log (1 / (δ / 9)) at hAω
    change (∑ i ∈ Finset.range T, directionCoeff T i * inner ℝ (Z i ω) (d i ω)) -
        (∑ i ∈ Finset.range T, if i = 0 then 0 else
          terminalPrevV T i / (2 * γ) * ‖d i ω‖ ^ 2) ≤
      ‖d 0 ω‖ ^ 2 / (γ * ((T : ℝ) + 1) ^ 2) +
        8 * σ ^ 2 * γ * Real.log (1 / (8 * δ / 9)) at hBω
    have hdet := terminal_deterministic_bound f hL hT (fun i => X i ω) (fun i => Z i ω)
      (y ω) hγ hsmall (fun i hi => hX i hi ω)
    have hd0 : ‖d 0 ω‖ ^ 2 = 2 * sqDistance (y ω) (X 0 ω) := by
      unfold d terminalDirection sqDistance
      simp only [terminalReference_zero]
      ring
    rw [hd0] at hBω
    have hlogN : Real.log (1 / (δ / 9)) = Real.log (1 / δ) + Real.log 9 := by
      rw [show 1 / (δ / 9) = (1 / δ) * 9 by field_simp [hδ0.ne']]
      exact Real.log_mul (by positivity) (by norm_num)
    have hlogI : Real.log (1 / (8 * δ / 9)) =
        Real.log (1 / δ) + Real.log (9 / 8) := by
      rw [show 1 / (8 * δ / 9) = (1 / δ) * (9 / 8) by field_simp [hδ0.ne']]
      exact Real.log_mul (by positivity) (by norm_num)
    rw [hlogN] at hAω
    rw [hlogI] at hBω
    have hpre : f.f (X T ω) - f.f (y ω) ≤
        2 * sqDistance (y ω) (X 0 ω) / (γ * ((T : ℝ) + 1)) +
        2 * sqDistance (y ω) (X 0 ω) / (γ * ((T : ℝ) + 1) ^ 2) +
        2 * σ ^ 2 * γ * harmonic T +
        9 * σ ^ 2 * γ * Real.log (1 / δ) +
        σ ^ 2 * γ * (Real.log 9 + 8 * Real.log (9 / 8)) := by
      dsimp only [d] at hdet hBω
      nlinarith
    have hinit := terminal_initial_terms_le
      (D := sqDistance (y ω) (X 0 ω)) (by unfold sqDistance; positivity) hγ hT
    have hpen : σ ^ 2 * γ * (Real.log 9 + 8 * Real.log (9 / 8)) ≤
        4 * σ ^ 2 * γ * harmonic T := by
      have hfour : (4 : ℝ) ≤ 4 * harmonic T := by nlinarith [one_le_harmonic hT]
      calc
        _ ≤ σ ^ 2 * γ * (4 * harmonic T) := mul_le_mul_of_nonneg_left
          (log_confidence_penalty_le_four.trans hfour)
          (mul_nonneg (sq_nonneg σ) hγ.le)
        _ = _ := by ring
    change f.f (X T ω) - f.f (y ω) ≤
      4 * sqDistance (y ω) (X 0 ω) / (γ * (T : ℝ)) +
        6 * σ ^ 2 * γ * harmonic T + 9 * σ ^ 2 * γ * Real.log (1 / δ)
    linarith
  have hmono := condExp_indicator_mono (μ := μ) (F := 𝒢 0)
    (hAmeas.inter hBmeas) hCmeas hsubset
  filter_upwards [hAB', hmono] with ω hab hm
  exact hab.trans hm

/-- Frozen exact statement for `lem:terminal-inequality`. -/
def TerminalInequalityStatement : Prop :=
  ∀ (Ω E : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω),
    @IsProbabilityMeasure Ω mΩ μ →
    ∀ [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (𝒢 : Filtration ℕ mΩ) (L σ γ : ℝ) (f : SmoothConvexObjective E L)
      (X Z : ℕ → Ω → E) (y : Ω → E),
      0 < L → 0 < σ → 0 < γ → γ ≤ 1 / (2 * L) →
      (∀ i, StronglyMeasurable[𝒢 i] (X i)) →
      (∀ i, StronglyMeasurable[𝒢 (i + 1)] (Z i)) →
      (∀ i, ConditionalNoise μ (𝒢 i) σ (Z i)) →
      StronglyMeasurable[𝒢 0] y →
      ∀ T : ℕ, 0 < T →
      (∀ i ∈ Finset.range T, ∀ ω,
        X (i + 1) ω = X i ω - γ • (gradient f.f (X i ω) + Z i ω)) →
      ∀ δ : ℝ, 0 < δ → δ < 1 →
      (fun _ => 1 - δ) ≤ᵐ[μ]
        μ[(terminalInequalityEvent f T σ γ δ X y).indicator (fun _ => (1 : ℝ)) | 𝒢 0]

theorem terminalInequality_proved : TerminalInequalityStatement := by
  intro Ω E mΩ μ hμ _ _ _ 𝒢 L σ γ f X Z y hL hσ hγ hsmall hXm hZm hZn hym
    T hT hX δ hδ0 hδ1
  letI : IsProbabilityMeasure μ := hμ
  exact terminal_inequality_conditional f hL hT hσ hγ hsmall X Z y hXm hZm hZn hym hX hδ0 hδ1

end TimeUniformSGD
