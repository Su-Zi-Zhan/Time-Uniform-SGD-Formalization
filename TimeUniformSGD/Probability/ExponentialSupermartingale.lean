import TimeUniformSGD.Probability.DirectionalMGF
import TimeUniformSGD.Probability.Localization
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Nonnegative multiplicative supermartingales without regular conditional probabilities.
The conditional multiplication lemma uses bounded truncations of an arbitrary nonnegative,
past-measurable factor, so every conditional expectation below is applied to an integrable input. -/
namespace TimeUniformSGD

open MeasureTheory ProbabilityTheory Filter
set_option autoImplicit false

variable {Ω : Type*} {F mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Pull a possibly unbounded nonnegative past-measurable factor through a one-step conditional
expectation inequality. Truncation and monotone convergence establish product integrability. -/
theorem integrable_mul_of_condExp_le_one {X Y : Ω → ℝ} (hF : F ≤ mΩ)
    (hXm : StronglyMeasurable[F] X) (hX0 : ∀ ω, 0 ≤ X ω) (hXI : Integrable X μ)
    (hY0 : ∀ ω, 0 ≤ Y ω) (hYI : Integrable Y μ)
    (hYc : μ[Y | F] ≤ᵐ[μ] (fun _ => (1 : ℝ))) :
    Integrable (fun ω => X ω * Y ω) μ ∧
      ∫ ω, X ω * Y ω ∂μ ≤ ∫ ω, X ω ∂μ := by
  let Xn : ℕ → Ω → ℝ := fun n ω => min (X ω) n
  have hXnm (n : ℕ) : StronglyMeasurable[F] (Xn n) :=
    continuous_min.comp_stronglyMeasurable (hXm.prodMk stronglyMeasurable_const)
  have hXn0 (n : ℕ) (ω : Ω) : 0 ≤ Xn n ω :=
    le_min (hX0 ω) (Nat.cast_nonneg n)
  have hXnb (n : ℕ) : ∀ᵐ ω ∂μ, ‖Xn n ω‖ ≤ n := by
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hXn0 n ω)]
    exact min_le_right _ _
  have hPnI (n : ℕ) : Integrable (fun ω => Xn n ω * Y ω) μ :=
    hYI.bdd_mul ((hXnm n).mono hF).aestronglyMeasurable (hXnb n)
  have hXnI (n : ℕ) : Integrable (Xn n) μ :=
    hXI.mono' ((hXnm n).mono hF).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hXn0 n ω)]
        exact min_le_left (X ω) (n : ℝ))
  have hPn_le (n : ℕ) : ∫ ω, Xn n ω * Y ω ∂μ ≤ ∫ ω, X ω ∂μ := by
    have hc := condExp_mul_of_stronglyMeasurable_left (hXnm n) (hPnI n) hYI
    have hcondprod : Integrable (fun ω => Xn n ω * (μ[Y | F]) ω) μ :=
      integrable_condExp.bdd_mul ((hXnm n).mono hF).aestronglyMeasurable (hXnb n)
    calc
      ∫ ω, Xn n ω * Y ω ∂μ = ∫ ω, (μ[fun ω => Xn n ω * Y ω | F]) ω ∂μ :=
        (integral_condExp (μ := μ) (f := fun ω => Xn n ω * Y ω) hF).symm
      _ = ∫ ω, Xn n ω * (μ[Y | F]) ω ∂μ := integral_congr_ae hc
      _ ≤ ∫ ω, Xn n ω * 1 ∂μ := integral_mono_ae
        hcondprod ((hXnI n).mul_const 1)
          (hYc.mono fun ω hω => mul_le_mul_of_nonneg_left hω (hXn0 n ω))
      _ ≤ ∫ ω, X ω ∂μ := by
        simp only [mul_one]
        exact integral_mono (hXnI n) hXI (fun ω => min_le_left _ _)
  have hPmeas : AEStronglyMeasurable (fun ω => X ω * Y ω) μ :=
    hXI.aestronglyMeasurable.mul hYI.aestronglyMeasurable
  have hPtend : ∀ ω, Tendsto (fun n => Xn n ω * Y ω) atTop (nhds (X ω * Y ω)) := by
    intro ω
    apply Tendsto.mul_const
    obtain ⟨n, hn⟩ := exists_nat_ge (X ω)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with k hk
    simp only [Xn]
    rw [min_eq_left]
    exact hn.trans (by exact_mod_cast hk)
  have hPfinite : HasFiniteIntegral (fun ω => X ω * Y ω) μ := by
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω =>
      mul_nonneg (hX0 ω) (hY0 ω))]
    have htlin := lintegral_tendsto_of_tendsto_of_monotone
      (μ := μ) (f := fun n ω => ENNReal.ofReal (Xn n ω * Y ω))
      (F := fun ω => ENNReal.ofReal (X ω * Y ω))
      (fun n => (hPnI n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      (Filter.Eventually.of_forall fun ω => fun n m hnm => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_min_left _ (Nat.cast_le.mpr hnm)) (hY0 ω)))
      (Filter.Eventually.of_forall fun ω => ENNReal.continuous_ofReal.tendsto _ |>.comp (hPtend ω))
    have hlin_le : ∫⁻ ω, ENNReal.ofReal (X ω * Y ω) ∂μ ≤
        ENNReal.ofReal (∫ ω, X ω ∂μ) := by
      apply le_of_tendsto' htlin
      intro n
      calc
        ∫⁻ ω, ENNReal.ofReal (Xn n ω * Y ω) ∂μ =
            ENNReal.ofReal (∫ ω, Xn n ω * Y ω ∂μ) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hPnI n)
            (Filter.Eventually.of_forall fun ω => mul_nonneg (hXn0 n ω) (hY0 ω))]
        _ ≤ ENNReal.ofReal (∫ ω, X ω ∂μ) := ENNReal.ofReal_le_ofReal (hPn_le n)
    exact hlin_le.trans_lt ENNReal.coe_lt_top
  have hPI : Integrable (fun ω => X ω * Y ω) μ := ⟨hPmeas, hPfinite⟩
  refine ⟨hPI, ?_⟩
  have ht := integral_tendsto_of_tendsto_of_monotone hPnI hPI
    (Filter.Eventually.of_forall fun ω => fun n m hnm =>
      mul_le_mul_of_nonneg_right (min_le_min_left _ (Nat.cast_le.mpr hnm)) (hY0 ω))
    (Filter.Eventually.of_forall hPtend)
  exact le_of_tendsto' ht hPn_le

/-- Multiplicative process whose `n`-th factor is observed between local times `n` and `n+1`. -/
def multiplicativeProcess (Y : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 1
  | n + 1, ω => multiplicativeProcess Y n ω * Y n ω

@[simp] theorem multiplicativeProcess_zero (Y : ℕ → Ω → ℝ) :
    multiplicativeProcess Y 0 = fun _ => 1 := rfl

@[simp] theorem multiplicativeProcess_succ (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    multiplicativeProcess Y (n + 1) ω = multiplicativeProcess Y n ω * Y n ω := rfl

variable {𝒢 : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ}

theorem multiplicativeProcess_stronglyAdapted
    (hYm : ∀ n, StronglyMeasurable[𝒢 (n + 1)] (Y n)) :
    StronglyAdapted 𝒢 (multiplicativeProcess Y) := by
  intro n
  induction n with
  | zero => exact stronglyMeasurable_const
  | succ n ih =>
    exact (ih.mono (𝒢.mono (Nat.le_succ n))).mul (hYm n)

theorem multiplicativeProcess_nonneg (hY0 : ∀ n ω, 0 ≤ Y n ω) :
    0 ≤ multiplicativeProcess Y := by
  intro n ω
  induction n with
  | zero => simp
  | succ n ih => exact mul_nonneg ih (hY0 n ω)

theorem multiplicativeProcess_integrable_and_integral_le
    (hYm : ∀ n, StronglyMeasurable[𝒢 (n + 1)] (Y n))
    (hY0 : ∀ n ω, 0 ≤ Y n ω) (hYI : ∀ n, Integrable (Y n) μ)
    (hYc : ∀ n, μ[Y n | 𝒢 n] ≤ᵐ[μ] (fun _ => (1 : ℝ))) :
    ∀ n, Integrable (multiplicativeProcess Y n) μ ∧
      ∫ ω, multiplicativeProcess Y n ω ∂μ ≤ 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := integrable_mul_of_condExp_le_one (𝒢.le n)
      (multiplicativeProcess_stronglyAdapted hYm n)
      (multiplicativeProcess_nonneg hY0 n) ih.1 (hY0 n) (hYI n) (hYc n)
    exact ⟨hstep.1, hstep.2.trans ih.2⟩

/-- The explicit multiplicative process is a nonnegative supermartingale. -/
theorem multiplicativeProcess_supermartingale
    (hYm : ∀ n, StronglyMeasurable[𝒢 (n + 1)] (Y n))
    (hY0 : ∀ n ω, 0 ≤ Y n ω) (hYI : ∀ n, Integrable (Y n) μ)
    (hYc : ∀ n, μ[Y n | 𝒢 n] ≤ᵐ[μ] (fun _ => (1 : ℝ))) :
    Supermartingale (multiplicativeProcess Y) 𝒢 μ := by
  have hMI := multiplicativeProcess_integrable_and_integral_le hYm hY0 hYI hYc
  apply supermartingale_nat (multiplicativeProcess_stronglyAdapted hYm) (fun n => (hMI n).1)
  intro n
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (multiplicativeProcess_stronglyAdapted hYm n) (hMI (n + 1)).1 (hYI n)
  filter_upwards [hpull, hYc n] with ω hp hc
  change (μ[multiplicativeProcess Y n * Y n | 𝒢 n]) ω ≤ multiplicativeProcess Y n ω
  simp only [Pi.mul_apply] at hp
  rw [hp]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hc (multiplicativeProcess_nonneg hY0 n ω)

/-- Conditional Markov bound for a nonnegative integrable random variable whose conditional mean
is at most one. The event is written as a strict upper tail so its complement is a closed bound. -/
theorem condExp_indicator_gt_le {X : Ω → ℝ} (hF : F ≤ mΩ)
    (hXm : StronglyMeasurable X) (hX0 : ∀ ω, 0 ≤ X ω) (hXI : Integrable X μ)
    (hXc : μ[X | F] ≤ᵐ[μ] (fun _ => (1 : ℝ))) {c : ℝ} (hc : 0 < c) :
    μ[{ω | c < X ω}.indicator (fun _ => (1 : ℝ)) | F] ≤ᵐ[μ]
      (fun _ => 1 / c) := by
  let A : Set Ω := {ω | c < X ω}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hXm.measurable
  have hAI : Integrable (A.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hA
  have hscaleI : Integrable ((1 / c) • X) μ := by
    change Integrable (fun ω => (1 / c) * X ω) μ
    exact hXI.const_mul _
  have hmono := condExp_mono (m := F) hAI hscaleI
    (Filter.Eventually.of_forall fun ω => by
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]
        dsimp [A] at hω
        change 1 ≤ (1 / c) * X ω
        rw [one_div_mul_eq_div]
        exact (le_div_iff₀ hc).mpr (by simpa using hω.le)
      · rw [Set.indicator_of_notMem hω]
        change 0 ≤ (1 / c) * X ω
        exact mul_nonneg (by positivity) (hX0 ω))
  have hscale := condExp_smul (μ := μ) (1 / c) X F
  filter_upwards [hmono, hscale, hXc] with ω hm hs hx
  simp only [Pi.smul_apply, smul_eq_mul] at hm hs
  rw [hs] at hm
  calc
    (μ[A.indicator (fun _ => (1 : ℝ)) | F]) ω ≤ (1 / c) * (μ[X | F]) ω := hm
    _ ≤ (1 / c) * 1 := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = 1 / c := mul_one _

/-- Conditional lower-tail form of `condExp_indicator_gt_le`. -/
theorem condExp_indicator_le_ge {X : Ω → ℝ} (hF : F ≤ mΩ)
    (hXm : StronglyMeasurable X) (hX0 : ∀ ω, 0 ≤ X ω) (hXI : Integrable X μ)
    (hXc : μ[X | F] ≤ᵐ[μ] (fun _ => (1 : ℝ))) {c : ℝ} (hc : 0 < c) :
    (fun _ => 1 - 1 / c) ≤ᵐ[μ]
      μ[{ω | X ω ≤ c}.indicator (fun _ => (1 : ℝ)) | F] := by
  let A : Set Ω := {ω | c < X ω}
  let B : Set Ω := {ω | X ω ≤ c}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hXm.measurable
  have hB : MeasurableSet B := measurableSet_le hXm.measurable measurable_const
  have hAI : Integrable (A.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hA
  have hBI : Integrable (B.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hB
  have hpartition : B.indicator (fun _ => (1 : ℝ)) =
      (fun _ => (1 : ℝ)) - A.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases hω : X ω ≤ c
    · have hn : ω ∉ A := not_lt_of_ge hω
      simp [B, A, hω, hn]
    · have hp : ω ∈ A := lt_of_not_ge hω
      simp [B, A, hω, hp]
  have hsub := condExp_sub (integrable_const (1 : ℝ)) hAI F
  have htail := condExp_indicator_gt_le hF hXm hX0 hXI hXc hc
  filter_upwards [hsub, htail] with ω hs ht
  simp only [Pi.sub_apply, condExp_const hF (1 : ℝ)] at hs
  rw [hpartition]
  rw [hs]
  exact sub_le_sub_left ht 1

/-- Conditional Ville bound at a fixed terminal time of a nonnegative supermartingale. -/
theorem Supermartingale.condExp_terminal_le_one {M : ℕ → Ω → ℝ}
    (hM : Supermartingale M 𝒢 μ) (hM0 : M 0 = fun _ => (1 : ℝ)) (n : ℕ) :
    μ[M n | 𝒢 0] ≤ᵐ[μ] (fun _ => (1 : ℝ)) := by
  have h := hM.2.1 0 n (Nat.zero_le n)
  simpa only [hM0] using h

/-- Conditional finite-horizon Ville inequality for a nonnegative supermartingale starting at one. -/
theorem Supermartingale.condExp_max_le_one {M : ℕ → Ω → ℝ}
    (hM : Supermartingale M 𝒢 μ) (hM0 : M 0 = fun _ => (1 : ℝ))
    (hMnonneg : ∀ n ω, 0 ≤ M n ω) (N : ℕ) {c : ℝ} (hc : 0 < c) :
    (fun _ => 1 - 1 / c) ≤ᵐ[μ]
      μ[{ω | ∀ k ∈ Finset.range (N + 1), M k ω ≤ c}.indicator
        (fun _ => (1 : ℝ)) | 𝒢 0] := by
  let S : Set ℝ := {x | c < x}
  let τ : Ω → WithTop ℕ := fun ω => (hittingBtwn M S 0 N ω : ℕ)
  let MS := stoppedProcess M τ
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_id
  have hτ : IsStoppingTime 𝒢 τ :=
    hM.stronglyAdapted.adapted.isStoppingTime_hittingBtwn hS
  have hMS : Supermartingale MS 𝒢 μ := by
    have hn := hM.neg.stoppedProcess hτ |>.neg
    have heq : -stoppedProcess (-M) τ = stoppedProcess M τ := by
      funext i ω
      simp only [Pi.neg_apply, stoppedProcess, stoppedValue, neg_neg]
    rw [heq] at hn
    exact hn
  have hMS0 : MS 0 = fun _ => (1 : ℝ) := by
    funext ω
    change M (min (↑(0 : ℕ) : WithTop ℕ) (τ ω)).untopA ω = 1
    simpa using congrFun hM0 ω
  have hMSc := Supermartingale.condExp_terminal_le_one hMS hMS0 N
  have hMSnonneg (ω : Ω) : 0 ≤ MS N ω := by
    change 0 ≤ M (min (↑N : WithTop ℕ) (τ ω)).untopA ω
    exact hMnonneg _ _
  have hclosed := condExp_indicator_le_ge (𝒢.le 0)
    ((hMS.stronglyMeasurable N).mono (𝒢.le N)) hMSnonneg (hMS.integrable N) hMSc hc
  let A : Set Ω := {ω | MS N ω ≤ c}
  let B : Set Ω := {ω | ∀ k ∈ Finset.range (N + 1), M k ω ≤ c}
  have hA : MeasurableSet[mΩ] A :=
    measurableSet_le ((hMS.stronglyMeasurable N).mono (𝒢.le N)).measurable measurable_const
  have hB : MeasurableSet[mΩ] B := by
    have heq : B = ⋂ k ∈ Finset.range (N + 1), {ω | M k ω ≤ c} := by
      ext ω
      simp only [B, Set.mem_setOf_eq, Set.mem_iInter]
    rw [heq]
    exact (Finset.range (N + 1)).measurableSet_biInter fun k _ =>
      measurableSet_le ((hM.stronglyMeasurable k).mono (𝒢.le k)).measurable measurable_const
  have hAB : A ⊆ B := by
    intro ω hω k hk
    by_contra hkc
    have hkN : k ≤ N := Nat.le_of_lt_succ (by simpa using hk)
    have hhit : ∃ j ∈ Set.Icc (0 : ℕ) N, M j ω ∈ S :=
      ⟨k, ⟨Nat.zero_le k, hkN⟩, by simpa only [S, Set.mem_setOf_eq, not_le] using hkc⟩
    have hstop := stoppedValue_hittingBtwn_mem hhit
    have hτN : τ ω ≤ (N : WithTop ℕ) := by
      simp only [τ]
      exact_mod_cast (hittingBtwn_le (u := M) (s := S) (n := 0) (m := N) ω)
    have heq : MS N ω = stoppedValue M τ ω := by
      change M (min (↑N : WithTop ℕ) (τ ω)).untopA ω = M (τ ω).untopA ω
      rw [min_eq_right hτN]
    have hω' : MS N ω ≤ c := hω
    rw [heq] at hω'
    dsimp only [S, Set.mem_setOf_eq] at hstop
    change c < stoppedValue M τ ω at hstop
    exact (not_lt_of_ge hω') hstop
  have hmono := condExp_indicator_mono (μ := μ) (F := 𝒢 0) hA hB hAB
  filter_upwards [hclosed, hmono] with ω hs hm
  exact hs.trans hm

/-- The explicit multiplicative process satisfies the finite-horizon conditional Ville bound. -/
theorem multiplicativeProcess_max_bound
    (hYm : ∀ n, StronglyMeasurable[𝒢 (n + 1)] (Y n))
    (hY0 : ∀ n ω, 0 ≤ Y n ω) (hYI : ∀ n, Integrable (Y n) μ)
    (hYc : ∀ n, μ[Y n | 𝒢 n] ≤ᵐ[μ] (fun _ => (1 : ℝ)))
    (N : ℕ) {c : ℝ} (hc : 0 < c) :
    (fun _ => 1 - 1 / c) ≤ᵐ[μ]
      μ[{ω | ∀ k ∈ Finset.range (N + 1), multiplicativeProcess Y k ω ≤ c}.indicator
        (fun _ => (1 : ℝ)) | 𝒢 0] := by
  exact Supermartingale.condExp_max_le_one
    (multiplicativeProcess_supermartingale hYm hY0 hYI hYc)
    (multiplicativeProcess_zero Y) (multiplicativeProcess_nonneg hY0) N hc

/-- A finite-horizon conditional Ville inequality for the explicit multiplicative process. -/
theorem multiplicativeProcess_terminal_bound
    (hYm : ∀ n, StronglyMeasurable[𝒢 (n + 1)] (Y n))
    (hY0 : ∀ n ω, 0 ≤ Y n ω) (hYI : ∀ n, Integrable (Y n) μ)
    (hYc : ∀ n, μ[Y n | 𝒢 n] ≤ᵐ[μ] (fun _ => (1 : ℝ)))
    (N : ℕ) {c : ℝ} (hc : 0 < c) :
    (fun _ => 1 - 1 / c) ≤ᵐ[μ]
      μ[{ω | multiplicativeProcess Y N ω ≤ c}.indicator (fun _ => (1 : ℝ)) | 𝒢 0] := by
  have hM := multiplicativeProcess_supermartingale hYm hY0 hYI hYc
  exact condExp_indicator_le_ge (𝒢.le 0)
    ((multiplicativeProcess_stronglyAdapted hYm N).mono (𝒢.le N))
    (multiplicativeProcess_nonneg hY0 N)
    (multiplicativeProcess_integrable_and_integral_le hYm hY0 hYI hYc N).1
    (Supermartingale.condExp_terminal_le_one hM (multiplicativeProcess_zero Y) N) hc

theorem multiplicativeProcess_exp_sum (A : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    multiplicativeProcess (fun n ω => Real.exp (A n ω)) N ω =
      Real.exp (∑ n ∈ Finset.range N, A n ω) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [multiplicativeProcess_succ, ih, Finset.sum_range_succ, Real.exp_add]

/-- Turn a conditional indicator lower bound into an ordinary probability lower bound. -/
theorem measure_ge_of_condExp_indicator_ge {A : Set Ω} (hA : MeasurableSet A)
    (hF : F ≤ mΩ) {p : ℝ}
    (hp : (fun _ => p) ≤ᵐ[μ] μ[A.indicator (fun _ => (1 : ℝ)) | F]) :
    ENNReal.ofReal p ≤ μ A := by
  have h := integral_mono_ae (integrable_const p) integrable_condExp hp
  rw [integral_condExp hF, integral_indicator hA, setIntegral_const] at h
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul] at h
  have hh := ENNReal.ofReal_le_ofReal h
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ A)] using hh

/-- Infinite-horizon Ville inequality obtained by continuity from above of finite-block events. -/
theorem Supermartingale.measure_all_le {M : ℕ → Ω → ℝ}
    (hM : Supermartingale M 𝒢 μ) (hM0 : M 0 = fun _ => (1 : ℝ))
    (hMnonneg : ∀ n ω, 0 ≤ M n ω) {c : ℝ} (hc : 0 < c) :
    ENNReal.ofReal (1 - 1 / c) ≤ μ {ω | ∀ n, M n ω ≤ c} := by
  let A : ℕ → Set Ω := fun n => {ω | ∀ k ∈ Finset.range (n + 1), M k ω ≤ c}
  have hA (n : ℕ) : MeasurableSet (A n) := by
    have he : A n = ⋂ k ∈ Finset.range (n + 1), {ω | M k ω ≤ c} := by
      ext ω
      simp only [A, Set.mem_setOf_eq, Set.mem_iInter]
    rw [he]
    exact (Finset.range (n + 1)).measurableSet_biInter fun k _ =>
      measurableSet_le ((hM.stronglyMeasurable k).mono (𝒢.le k)).measurable measurable_const
  have hmono : Antitone A := by
    intro n m hnm ω hω k hk
    exact hω k (Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le (by omega)))
  have he : {ω | ∀ n, M n ω ≤ c} = ⋂ n, A n := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, A]
    constructor
    · exact fun h n k _ => h k
    · exact fun h n => h n n (Finset.mem_range.mpr (Nat.lt_succ_self n))
  rw [he, hmono.measure_iInter (fun n => (hA n).nullMeasurableSet)
    ⟨0, measure_ne_top μ _⟩]
  exact le_iInf fun n => measure_ge_of_condExp_indicator_ge (hA n) (𝒢.le 0)
    (Supermartingale.condExp_max_le_one hM hM0 hMnonneg n hc)

/-- All partial sums of an exponential process lie below one common logarithmic boundary. -/
theorem exponential_sum_all_bound {A : ℕ → Ω → ℝ}
    (hAm : ∀ n, StronglyMeasurable[𝒢 (n + 1)] (A n))
    (hAI : ∀ n, Integrable (fun ω => Real.exp (A n ω)) μ)
    (hAc : ∀ n, μ[fun ω => Real.exp (A n ω) | 𝒢 n] ≤ᵐ[μ] (fun _ => (1 : ℝ)))
    {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (1 - δ) ≤
      μ {ω | ∀ n, (∑ i ∈ Finset.range n, A i ω) ≤ Real.log (1 / δ)} := by
  have hYm n := Real.continuous_exp.comp_stronglyMeasurable (hAm n)
  have hM := multiplicativeProcess_supermartingale hYm
    (fun n ω => Real.exp_nonneg _) hAI hAc
  have h := Supermartingale.measure_all_le hM (multiplicativeProcess_zero _)
    (multiplicativeProcess_nonneg (fun n ω => Real.exp_nonneg _)) (one_div_pos.mpr hδ)
  have he : {ω | ∀ n, multiplicativeProcess (fun i ω => Real.exp (A i ω)) n ω ≤ 1 / δ} =
      {ω | ∀ n, (∑ i ∈ Finset.range n, A i ω) ≤ Real.log (1 / δ)} := by
    ext ω
    simp only [Set.mem_setOf_eq, multiplicativeProcess_exp_sum]
    exact forall_congr' fun n => (Real.le_log_iff_exp_le (one_div_pos.mpr hδ)).symm
  simpa only [one_div_one_div, he] using h

end TimeUniformSGD
