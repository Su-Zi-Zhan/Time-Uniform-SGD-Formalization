import TimeUniformSGD.Probability.Coverage
import TimeUniformSGD.Probability.AdaptedProcess
import TimeUniformSGD.Probability.NormMartingale
import TimeUniformSGD.Optimization.OneStep

namespace TimeUniformSGD

set_option autoImplicit false

universe uE uΩ uSeed

open MeasureTheory ProbabilityTheory

noncomputable def radiusConstant (R σ Q ηmax β : ℝ) : ℝ :=
  let ell := Real.log (2 / β)
  let C := R ^ 2 / 2 + σ ^ 2 * Q / 2 + σ ^ 2 * ηmax ^ 2 * ell / 2
  let q := σ ^ 2 * Q * ell
  (Real.sqrt (C + 4 * q) + 2 * Real.sqrt q) ^ 2

/-- Source: lem:global-radius, with summability stated before using the real tsum. -/
def GlobalRadiusStatement : Prop :=
  ∀ L R σ : ℝ, 0 < L → 0 < R → 0 < σ →
    ∀ (P : ProblemInstance.{uE, uΩ, uSeed} L R σ) (η : Schedule),
      (∀ t, 0 ≤ η t ∧ η t ≤ 1 / (2 * L)) →
      Summable (fun t => (η t) ^ 2) →
      ∀ β : ℝ, 0 < β → β < 1 →
        ENNReal.ofReal (1 - β) ≤ P.μ {ω | ∀ t : ℕ,
          sqDistance (sgd P η t ω) P.xstar ≤
            radiusConstant R σ (∑' t, (η t) ^ 2) (sSup (Set.range η)) β}

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem sqDistance_comm (x y : E) : sqDistance x y = sqDistance y x := by
  simp only [sqDistance, norm_sub_rev x y]

/-- Nonexpansiveness relative to an optimizer at the manuscript's allowed step sizes. -/
theorem gradient_step_sqDistance_le {L : ℝ} (f : SmoothConvexObjective E L)
    (hL : 0 < L) (x z : E) (hz : ∀ a, f.f z ≤ f.f a)
    {η : ℝ} (hη : 0 ≤ η) (hsmall : η ≤ 1 / (2 * L)) :
    sqDistance (x - η • gradient f.f x) z ≤ sqDistance x z := by
  rcases hη.eq_or_lt with he | hp
  · simp [← he]
  have h := one_step_inequality f hL x (0 : E) z η hp hsmall
  simp only [add_zero, inner_zero_left, norm_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, add_zero] at h
  have hn := hz (x - η • gradient f.f x)
  have hd : 0 ≤ (sqDistance z x - sqDistance z (x - η • gradient f.f x)) / η := by
    linarith
  have := (le_div_iff₀ hp).mp hd
  rw [sqDistance_comm z x, sqDistance_comm z (x - η • gradient f.f x)] at this
  linarith

/-- Exact stochastic squared-distance recursion after the deterministic gradient step. -/
theorem radius_distance_step {L : ℝ} (f : SmoothConvexObjective E L)
    (hL : 0 < L) (x z Z : E) (hz : ∀ a, f.f z ≤ f.f a)
    {η : ℝ} (hη : 0 ≤ η) (hsmall : η ≤ 1 / (2 * L)) :
    sqDistance (x - η • (gradient f.f x + Z)) z ≤ sqDistance x z +
      η ^ 2 / 2 * ‖Z‖ ^ 2 - η * inner ℝ Z (x - η • gradient f.f x - z) := by
  have h := gradient_step_sqDistance_le f hL x z hz hη hsmall
  have he := sqDistance_update z (x - η • gradient f.f x) Z η
  have hx : x - η • gradient f.f x - η • Z = x - η • (gradient f.f x + Z) := by module
  rw [hx, sqDistance_comm z (x - η • gradient f.f x),
    sqDistance_comm z (x - η • (gradient f.f x + Z))] at he
  linarith

end Geometry

/-- The positive root used to close the first-exit contradiction, including zero noise energy. -/
theorem radius_root_identity {C q : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q) :
    let b := (Real.sqrt (C + 4 * q) + 2 * Real.sqrt q) ^ 2
    b = C + 4 * Real.sqrt (b * q) := by
  dsimp only
  have ha : 0 ≤ Real.sqrt (C + 4 * q) + 2 * Real.sqrt q := by positivity
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]
  have hs := Real.sq_sqrt (show 0 ≤ C + 4 * q by positivity)
  have hsq := Real.sq_sqrt hq
  nlinarith

/-- A first-exit induction retains the last, possibly overshooting, update. -/
theorem radius_no_exit {D energy noise : ℕ → ℝ} {b C E M : ℝ}
    (hD0 : D 0 ≤ C) (hE : ∀ n, (∑ i ∈ Finset.range n, energy i) ≤ E)
    (hM : ∀ n, (∑ i ∈ Finset.range n, noise i) ≤ M)
    (hstep : ∀ n, (∀ k ≤ n, D k ≤ b) → D (n + 1) ≤ D n + energy n + noise n)
    (hclose : C + E + M ≤ b) (hE0 : 0 ≤ E) (hM0 : 0 ≤ M) :
    ∀ n, D n ≤ b := by
  have hprefix : ∀ n, D n ≤ C + (∑ i ∈ Finset.range n, energy i) +
      (∑ i ∈ Finset.range n, noise i) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simpa using hD0
      | succ n =>
        have hprev : ∀ k ≤ n, D k ≤ b := by
          intro k hk
          have hd := ih k (by omega)
          have he := hE k
          have hm := hM k
          linarith
        have hs := hstep n hprev
        have hd := ih n (Nat.lt_succ_self n)
        simp only [Finset.sum_range_succ]
        linarith
  intro n
  have hd := hprefix n
  have he := hE n
  have hm := hM n
  linarith

section Concentration

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {𝒢 : Filtration ℕ mΩ} {Z u : ℕ → Ω → E} {σ : ℝ}

/-- One event controls every partial sum of the weighted norm-square exponential. -/
theorem norm_energy_all_bound (hσ : 0 < σ)
    (hZm : ∀ i, StronglyMeasurable[𝒢 (i + 1)] (Z i))
    (hZn : ∀ i, ConditionalNoise μ (𝒢 i) σ (Z i))
    (θ : ℕ → ℝ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (1 - δ) ≤ μ {ω | ∀ n,
      (∑ i ∈ Finset.range n, θ i * (‖Z i ω‖ ^ 2 / σ ^ 2 - 1)) ≤ Real.log (1 / δ)} := by
  apply exponential_sum_all_bound (𝒢 := 𝒢)
  · intro i
    exact (show Continuous (fun z : E => θ i * (‖z‖ ^ 2 / σ ^ 2 - 1)) by
      fun_prop).comp_stronglyMeasurable (hZm i)
  · intro i
    exact (conditional_norm_fraction_mgf (𝒢.le i) hσ (hZn i) (hθ i).1 (hθ i).2).1
  · intro i
    exact (conditional_norm_fraction_mgf (𝒢.le i) hσ (hZn i) (hθ i).1 (hθ i).2).2
  · exact hδ

/-- One event controls every partial sum for an arbitrary predictable vector direction. -/
theorem directional_energy_all_bound (hσ : 0 < σ)
    (hZm : ∀ i, StronglyMeasurable[𝒢 (i + 1)] (Z i))
    (hZn : ∀ i, ConditionalNoise μ (𝒢 i) σ (Z i))
    (hum : ∀ i, StronglyMeasurable[𝒢 i] (u i)) (lam : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (1 - δ) ≤ μ {ω | ∀ n,
      (∑ i ∈ Finset.range n,
        (lam * inner ℝ (Z i ω) (u i ω) - 2 * σ ^ 2 * lam ^ 2 * ‖u i ω‖ ^ 2)) ≤
          Real.log (1 / δ)} := by
  apply exponential_sum_all_bound (𝒢 := 𝒢)
  · intro i
    exact (show Continuous (fun p : E × E =>
      lam * inner ℝ p.1 p.2 - 2 * σ ^ 2 * lam ^ 2 * ‖p.2‖ ^ 2) by
        fun_prop).comp_stronglyMeasurable ((hZm i).prodMk ((hum i).mono (𝒢.mono (Nat.le_succ i))))
  · intro i
    exact (conditional_directional_mgf_scaled (𝒢.le i) hσ (hZn i) (hum i) lam).1
  · intro i
    exact (conditional_directional_mgf_scaled (𝒢.le i) hσ (hZn i) (hum i) lam).2
  · exact hδ

end Concentration

section Stopping

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {𝒢 : Filtration ℕ mΩ}

noncomputable def radiusFirstExit (D : ℕ → Ω → ℝ) (b : ℝ) : Ω → WithTop ℕ :=
  hittingAfter D {x | b < x} 0

theorem radiusFirstExit_isStoppingTime {D : ℕ → Ω → ℝ}
    (hD : Adapted 𝒢 D) (b : ℝ) : IsStoppingTime 𝒢 (radiusFirstExit D b) :=
  hD.isStoppingTime_hittingAfter (measurableSet_lt measurable_const measurable_id)

/-- The predictable alive event includes exactly all times before the first exit. -/
theorem radius_before_exit_iff (D : ℕ → Ω → ℝ) (b : ℝ) (n : ℕ) (ω : Ω) :
    (n : WithTop ℕ) < radiusFirstExit D b ω ↔ ∀ k ≤ n, D k ω ≤ b := by
  have hh := hittingAfter_le_iff (u := D) (s := {x : ℝ | b < x}) (n := 0) (i := n) (ω := ω)
  change radiusFirstExit D b ω ≤ (n : WithTop ℕ) ↔
    ∃ j ∈ Set.Icc (0 : ℕ) n, b < D j ω at hh
  rw [lt_iff_not_ge, hh]
  simp only [Set.mem_Icc, Nat.zero_le, true_and, not_exists, not_and, not_lt]

noncomputable def radiusStoppedDirection (D : ℕ → Ω → ℝ) (v : ℕ → Ω → E)
    (η : ℕ → ℝ) (b : ℝ) (n : ℕ) : Ω → E :=
  {ω | (n : WithTop ℕ) < radiusFirstExit D b ω}.indicator (fun ω => (-η n) • v n ω)

theorem radiusStoppedDirection_measurable {D : ℕ → Ω → ℝ} {v : ℕ → Ω → E}
    (hD : Adapted 𝒢 D) (hv : StronglyAdapted 𝒢 v) (η : ℕ → ℝ) (b : ℝ) (n : ℕ) :
    StronglyMeasurable[𝒢 n] (radiusStoppedDirection D v η b n) := by
  apply ((show Continuous (fun x : E => (-η n) • x) by
    fun_prop).comp_stronglyMeasurable (hv n)).indicator
  exact (radiusFirstExit_isStoppingTime hD b).measurableSet_gt n

theorem radiusStoppedDirection_norm_sq {D : ℕ → Ω → ℝ} {v : ℕ → Ω → E}
    (hv : ∀ n ω, ‖v n ω‖ ^ 2 ≤ 2 * D n ω) (η : ℕ → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (n : ℕ) (ω : Ω) : ‖radiusStoppedDirection D v η b n ω‖ ^ 2 ≤ 2 * b * (η n) ^ 2 := by
  by_cases h : (n : WithTop ℕ) < radiusFirstExit D b ω
  · rw [radiusStoppedDirection, Set.indicator_of_mem (show ω ∈
      {ω | (n : WithTop ℕ) < radiusFirstExit D b ω} from h)]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
    have hd := (radius_before_exit_iff D b n ω).mp h n le_rfl
    have hvn := hv n ω
    nlinarith [mul_le_mul_of_nonneg_left (hvn.trans (mul_le_mul_of_nonneg_left hd (by norm_num)))
      (sq_nonneg (η n))]
  · rw [radiusStoppedDirection, Set.indicator_of_notMem (show ω ∉
      {ω | (n : WithTop ℕ) < radiusFirstExit D b ω} from h)]
    simp only [norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity

end Stopping

section EventAlgebra

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem measurableSet_all_sum_le {A : ℕ → Ω → ℝ}
    (hA : ∀ i, StronglyMeasurable (A i)) (c : ℝ) :
    MeasurableSet {ω | ∀ n, (∑ i ∈ Finset.range n, A i ω) ≤ c} := by
  have he : {ω | ∀ n, (∑ i ∈ Finset.range n, A i ω) ≤ c} =
      ⋂ n, {ω | (∑ i ∈ Finset.range n, A i ω) ≤ c} := by ext ω; simp
  rw [he]
  exact MeasurableSet.iInter fun n => measurableSet_le
    (Finset.stronglyMeasurable_fun_sum _ (fun i _ => hA i)).measurable measurable_const

theorem measure_inter_lower {A B : Set Ω} (hB : MeasurableSet B) {p q : ℝ}
    (hAprob : ENNReal.ofReal p ≤ μ A) (hBprob : ENNReal.ofReal q ≤ μ B) :
    ENNReal.ofReal (p + q - 1) ≤ μ (A ∩ B) := by
  have ha := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ A)).mp hAprob
  have hb := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ B)).mp hBprob
  have he := measureReal_union_add_inter (μ := μ) (s := A) hB
  have hu : μ.real (A ∪ B) ≤ 1 := measureReal_le_one
  apply ENNReal.ofReal_le_of_le_toReal
  change p + q - 1 ≤ μ.real (A ∩ B)
  change p ≤ μ.real A at ha
  change q ≤ μ.real B at hb
  linarith

end EventAlgebra

/-- Convert the normalized norm-square exponent into the manuscript energy bound. -/
theorem radius_energy_conversion (η z : ℕ → ℝ) {σ a Q ell : ℝ}
    (hσ : 0 < σ) (ha : 0 < a) (n : ℕ)
    (hQ : (∑ i ∈ Finset.range n, (η i) ^ 2) ≤ Q)
    (he : (∑ i ∈ Finset.range n,
      (η i) ^ 2 / a ^ 2 * ((z i) ^ 2 / σ ^ 2 - 1)) ≤ ell) :
    (∑ i ∈ Finset.range n, (η i) ^ 2 / 2 * (z i) ^ 2) ≤
      σ ^ 2 * Q / 2 + σ ^ 2 * a ^ 2 * ell / 2 := by
  have hm := mul_le_mul_of_nonneg_left he (show 0 ≤ σ ^ 2 * a ^ 2 / 2 by positivity)
  have hid : σ ^ 2 * a ^ 2 / 2 * (∑ i ∈ Finset.range n,
      (η i) ^ 2 / a ^ 2 * ((z i) ^ 2 / σ ^ 2 - 1)) =
      (∑ i ∈ Finset.range n, (η i) ^ 2 / 2 * (z i) ^ 2) -
        σ ^ 2 / 2 * (∑ i ∈ Finset.range n, (η i) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    field_simp
    <;> ring
  rw [hid] at hm
  have hq := mul_le_mul_of_nonneg_left hQ (show 0 ≤ σ ^ 2 / 2 by positivity)
  linarith

/-- The optimized directional boundary with the exact coefficient four. -/
theorem radius_optimal_parameter {σ b Q ell : ℝ} (hσ : 0 < σ)
    (hb : 0 < b) (hQ : 0 < Q) (hell : 0 < ell) :
    ∃ lam : ℝ, 0 < lam ∧
      4 * σ ^ 2 * b * lam * Q + ell / lam = 4 * Real.sqrt (b * (σ ^ 2 * Q * ell)) := by
  let s := Real.sqrt (b * (σ ^ 2 * Q * ell))
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = b * (σ ^ 2 * Q * ell) := Real.sq_sqrt (by positivity)
  refine ⟨ell / (2 * s), by positivity, ?_⟩
  change 4 * σ ^ 2 * b * (ell / (2 * s)) * Q + ell / (ell / (2 * s)) = 4 * s
  field_simp
  nlinarith

section Assembly

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {𝒢 : Filtration ℕ mΩ}

/-- Stopped-process radius estimate before solving its scalar closing inequality. -/
theorem global_radius_process_bound (D : ℕ → Ω → ℝ) (v Z : ℕ → Ω → E)
    (η : ℕ → ℝ) {σ a Q C0 b lam β : ℝ}
    (hσ : 0 < σ) (ha : 0 < a) (hQ0 : 0 ≤ Q) (hb : 0 ≤ b) (hlam : 0 < lam)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hη : ∀ i, 0 ≤ η i ∧ η i ≤ a)
    (hQ : ∀ n, (∑ i ∈ Finset.range n, (η i) ^ 2) ≤ Q)
    (hD : Adapted 𝒢 D) (hvm : StronglyAdapted 𝒢 v)
    (hv : ∀ n ω, ‖v n ω‖ ^ 2 ≤ 2 * D n ω)
    (hD0 : ∀ ω, D 0 ω ≤ C0)
    (hZm : ∀ i, StronglyMeasurable[𝒢 (i + 1)] (Z i))
    (hZn : ∀ i, ConditionalNoise μ (𝒢 i) σ (Z i))
    (hstep : ∀ n ω, D (n + 1) ω ≤ D n ω + (η n) ^ 2 / 2 * ‖Z n ω‖ ^ 2 -
      η n * inner ℝ (Z n ω) (v n ω))
    (hclose : C0 + (σ ^ 2 * Q / 2 + σ ^ 2 * a ^ 2 * Real.log (2 / β) / 2) +
      (4 * σ ^ 2 * b * lam * Q + Real.log (2 / β) / lam) ≤ b) :
    ENNReal.ofReal (1 - β) ≤ μ {ω | ∀ n, D n ω ≤ b} := by
  let u := radiusStoppedDirection D v η b
  let ell := Real.log (2 / β)
  let NE : ℕ → Ω → ℝ := fun i ω => (η i) ^ 2 / a ^ 2 * (‖Z i ω‖ ^ 2 / σ ^ 2 - 1)
  let DE : ℕ → Ω → ℝ := fun i ω =>
    lam * inner ℝ (Z i ω) (u i ω) - 2 * σ ^ 2 * lam ^ 2 * ‖u i ω‖ ^ 2
  let A : Set Ω := {ω | ∀ n, (∑ i ∈ Finset.range n, NE i ω) ≤ ell}
  let B : Set Ω := {ω | ∀ n, (∑ i ∈ Finset.range n, DE i ω) ≤ ell}
  have hell : 0 < ell := Real.log_pos ((lt_div_iff₀ hβ0).mpr (by linarith))
  have hum : ∀ n, StronglyMeasurable[𝒢 n] (u n) :=
    radiusStoppedDirection_measurable hD hvm η b
  have hu2 n ω : ‖u n ω‖ ^ 2 ≤ 2 * b * (η n) ^ 2 :=
    radiusStoppedDirection_norm_sq hv η hb n ω
  have hθ n : 0 ≤ (η n) ^ 2 / a ^ 2 ∧ (η n) ^ 2 / a ^ 2 ≤ 1 := by
    refine ⟨by positivity, (div_le_one (sq_pos_of_pos ha)).mpr ?_⟩
    nlinarith [(hη n).1, (hη n).2]
  have hA : ENNReal.ofReal (1 - β / 2) ≤ μ A := by
    have h := norm_energy_all_bound hσ hZm hZn (fun n => (η n) ^ 2 / a ^ 2) hθ
      (show 0 < β / 2 by positivity)
    have he : (1 : ℝ) / (β / 2) = 2 / β := by ring
    simpa only [A, NE, ell, he] using h
  have hB : ENNReal.ofReal (1 - β / 2) ≤ μ B := by
    have h := directional_energy_all_bound hσ hZm hZn hum lam
      (show 0 < β / 2 by positivity)
    have he : (1 : ℝ) / (β / 2) = 2 / β := by ring
    simpa only [B, DE, ell, he] using h
  have hBm : MeasurableSet B := by
    apply measurableSet_all_sum_le
    intro i
    exact (show Continuous (fun p : E × E =>
      lam * inner ℝ p.1 p.2 - 2 * σ ^ 2 * lam ^ 2 * ‖p.2‖ ^ 2) by
      fun_prop).comp_stronglyMeasurable
        (((hZm i).mono (𝒢.le (i + 1))).prodMk ((hum i).mono (𝒢.le i)))
  have hprob := measure_inter_lower hBm hA hB
  have hp : ENNReal.ofReal (1 - β) ≤ μ (A ∩ B) := by
    convert hprob using 2 <;> ring
  refine hp.trans (measure_mono ?_)
  intro ω hω
  obtain ⟨he, hd⟩ := hω
  apply radius_no_exit (D := fun n => D n ω)
    (energy := fun i => (η i) ^ 2 / 2 * ‖Z i ω‖ ^ 2)
    (noise := fun i => inner ℝ (Z i ω) (u i ω)) (hD0 ω)
    (E := σ ^ 2 * Q / 2 + σ ^ 2 * a ^ 2 * ell / 2)
    (M := 4 * σ ^ 2 * b * lam * Q + ell / lam)
  · intro n
    exact radius_energy_conversion η (fun i => ‖Z i ω‖) hσ ha n (hQ n) (he n)
  · intro n
    have hs := hd n
    change (∑ i ∈ Finset.range n,
      (lam * inner ℝ (Z i ω) (u i ω) - 2 * σ ^ 2 * lam ^ 2 * ‖u i ω‖ ^ 2)) ≤ ell at hs
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
    have hvsum : (∑ i ∈ Finset.range n, ‖u i ω‖ ^ 2) ≤ 2 * b * Q := by
      calc
        _ ≤ ∑ i ∈ Finset.range n, 2 * b * (η i) ^ 2 :=
          Finset.sum_le_sum (fun i _ => hu2 i ω)
        _ = 2 * b * (∑ i ∈ Finset.range n, (η i) ^ 2) := (Finset.mul_sum ..).symm
        _ ≤ 2 * b * Q := mul_le_mul_of_nonneg_left (hQ n) (by positivity)
    have hvb := mul_le_mul_of_nonneg_left hvsum
      (show 0 ≤ 2 * σ ^ 2 * lam ^ 2 by positivity)
    have htarget : lam * (∑ i ∈ Finset.range n, inner ℝ (Z i ω) (u i ω)) ≤
        lam * (4 * σ ^ 2 * b * lam * Q + ell / lam) := by
      have hl : lam * (ell / lam) = ell := by field_simp
      nlinarith
    exact (mul_le_mul_iff_right₀ hlam).mp htarget
  · intro n hn
    have halive := (radius_before_exit_iff D b n ω).mpr hn
    have hue : u n ω = (-η n) • v n ω := by
      exact Set.indicator_of_mem (show ω ∈
        {ω | (n : WithTop ℕ) < radiusFirstExit D b ω} from halive) _
    rw [hue, inner_smul_right]
    simpa only [neg_mul, sub_eq_add_neg] using hstep n ω
  · exact hclose
  · positivity
  · positivity

end Assembly

/-- The all-time radius theorem for the actual oracle SGD trajectory. -/
theorem globalRadius_proved : GlobalRadiusStatement := by
  intro L R σ hL hR hσ P η hη hsum β hβ0 hβ1
  have hinit : sqDistance P.x0 P.xstar ≤ R ^ 2 / 2 := by
    unfold sqDistance
    nlinarith [P.initial_distance, norm_nonneg (P.x0 - P.xstar)]
  by_cases hz : ∀ n, η n = 0
  · have hηzero : η = fun _ => (0 : ℝ) := funext hz
    have hX (n : ℕ) (ω : P.Ω) : sgd P η n ω = P.x0 := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [sgd, hz n, zero_smul, sub_zero, ih]
    have hb : radiusConstant R σ (∑' t, (η t) ^ 2) (sSup (Set.range η)) β = R ^ 2 / 2 := by
      simp only [hηzero, zero_pow (by decide : 2 ≠ 0), tsum_zero, Set.range_const,
        csSup_singleton, radiusConstant, mul_zero, zero_mul, zero_div, add_zero,
        Real.sqrt_zero]
      exact Real.sq_sqrt (by positivity)
    have he : {ω | ∀ t, sqDistance (sgd P η t ω) P.xstar ≤
        radiusConstant R σ (∑' t, (η t) ^ 2) (sSup (Set.range η)) β} = Set.univ := by
      ext ω
      simp only [hX, hb, hinit, implies_true, Set.mem_setOf_eq, Set.mem_univ]
    rw [he, measure_univ]
    exact (ENNReal.ofReal_le_one).mpr (by linarith)
  push_neg at hz
  obtain ⟨k, hk⟩ := hz
  have hkpos : 0 < η k := lt_of_le_of_ne (hη k).1 (Ne.symm hk)
  let a := sSup (Set.range η)
  let Q := ∑' i, (η i) ^ 2
  have hab : BddAbove (Set.range η) := ⟨1 / (2 * L), by
    rintro x ⟨i, rfl⟩
    exact (hη i).2⟩
  have hηa (i : ℕ) : η i ≤ a := le_csSup hab (Set.mem_range_self i)
  have ha : 0 < a := hkpos.trans_le (hηa k)
  have hQp : 0 < Q := (sq_pos_of_pos hkpos).trans_le
    (hsum.le_tsum k (fun i hi => sq_nonneg (η i)))
  have hQ (n : ℕ) : (∑ i ∈ Finset.range n, (η i) ^ 2) ≤ Q :=
    hsum.sum_le_tsum _ (fun i hi => sq_nonneg (η i))
  let ell := Real.log (2 / β)
  let C := R ^ 2 / 2 + σ ^ 2 * Q / 2 + σ ^ 2 * a ^ 2 * ell / 2
  let q := σ ^ 2 * Q * ell
  let b := radiusConstant R σ Q a β
  have hell : 0 < ell := Real.log_pos ((lt_div_iff₀ hβ0).mpr (by linarith))
  have hC : 0 < C := by dsimp only [C]; positivity
  have hq : 0 < q := by dsimp only [q]; positivity
  have hroot : b = C + 4 * Real.sqrt (b * q) := radius_root_identity hC.le hq.le
  have hb : 0 < b := by rw [hroot]; positivity
  obtain ⟨lam, hlam, hopt⟩ := radius_optimal_parameter hσ hb hQp hell
  let D : ℕ → P.Ω → ℝ := fun n ω => sqDistance (sgd P η n ω) P.xstar
  let v : ℕ → P.Ω → P.E := fun n ω =>
    sgd P η n ω - η n • gradient P.objective.f (sgd P η n ω) - P.xstar
  have hDm : Adapted P.F D := by
    intro n
    exact (show Continuous (fun x : P.E => sqDistance x P.xstar) by
      unfold sqDistance; fun_prop).measurable.comp (sgd_adapted P η n)
  have hvm : StronglyAdapted P.F v := by
    intro n
    exact ((continuous_id.sub ((objective_gradient_continuous P hL.le).const_smul (η n))).sub
      continuous_const).comp_stronglyMeasurable (sgd_stronglyAdapted P η n)
  have hv n ω : ‖v n ω‖ ^ 2 ≤ 2 * D n ω := by
    have h := gradient_step_sqDistance_le P.objective hL (sgd P η n ω) P.xstar
      P.minimizes (hη n).1 (hη n).2
    dsimp only [v, D, sqDistance] at h ⊢
    linarith
  have hs n ω : D (n + 1) ω ≤ D n ω + (η n) ^ 2 / 2 * ‖oracleNoise P η n ω‖ ^ 2 -
      η n * inner ℝ (oracleNoise P η n ω) (v n ω) := by
    have h := radius_distance_step P.objective hL (sgd P η n ω) P.xstar
      (oracleNoise P η n ω) P.minimizes (hη n).1 (hη n).2
    have hx : sgd P η (n + 1) ω = sgd P η n ω - η n •
        (gradient P.objective.f (sgd P η n ω) + oracleNoise P η n ω) := by
      unfold oracleNoise
      simp only [add_sub_cancel]
      rfl
    simpa only [D, v, hx] using h
  exact global_radius_process_bound D v (oracleNoise P η) η hσ ha hQp.le hb.le hlam hβ0 hβ1
    (fun i => ⟨(hη i).1, hηa i⟩) hQ hDm hvm hv (fun _ => hinit)
    (fun i => (oracleNoise_measurable P hL.le η i).stronglyMeasurable)
    (oracleNoise_conditional P η) hs (by
      change R ^ 2 / 2 + (σ ^ 2 * Q / 2 + σ ^ 2 * a ^ 2 * ell / 2) +
        (4 * σ ^ 2 * b * lam * Q + ell / lam) ≤ b
      rw [hopt]
      change R ^ 2 / 2 + (σ ^ 2 * Q / 2 + σ ^ 2 * a ^ 2 * ell / 2) +
        4 * Real.sqrt (b * q) ≤ b
      dsimp only [C] at hroot
      linarith)

/-- Scalar calibration used by Algorithm 1; both energy assumptions are derived from its schedule. -/
theorem radius_calibration {R σ Q a α : ℝ} (hR : 0 < R) (hQ : 0 ≤ Q)
    (henergy : σ ^ 2 * Q ≤ R ^ 2) (hmax : σ ^ 2 * a ^ 2 ≤ R ^ 2)
    (hα0 : 0 < α) (hα1 : α < 1) :
    radiusConstant R σ Q a (α / 2) ≤ (81 / 4 : ℝ) * R ^ 2 * Real.log (4 / α) := by
  let ell := Real.log (4 / α)
  have hell1 : 1 ≤ ell := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < 4 / α)).mpr
    have h4 : (4 : ℝ) ≤ 4 / α := (le_div_iff₀ hα0).mpr (by linarith)
    exact Real.exp_one_lt_three.le.trans (by linarith)
  have hell : 0 ≤ ell := by linarith
  have hs := Real.sq_sqrt hell
  have hsq : Real.sqrt (σ ^ 2 * Q * ell) ≤ R * Real.sqrt ell := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [mul_le_mul_of_nonneg_right henergy hell]
  have hC : Real.sqrt (R ^ 2 / 2 + σ ^ 2 * Q / 2 + σ ^ 2 * a ^ 2 * ell / 2 +
      4 * (σ ^ 2 * Q * ell)) ≤ (5 / 2 : ℝ) * R * Real.sqrt ell := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · have h1 := mul_le_mul_of_nonneg_right hmax hell
      have h2 := mul_le_mul_of_nonneg_right henergy hell
      have h3 := mul_le_mul_of_nonneg_left hell1 (sq_nonneg R)
      nlinarith
  have he : (2 : ℝ) / (α / 2) = 4 / α := by ring
  simp only [radiusConstant, he]
  change (Real.sqrt (R ^ 2 / 2 + σ ^ 2 * Q / 2 + σ ^ 2 * a ^ 2 * ell / 2 +
      4 * (σ ^ 2 * Q * ell)) + 2 * Real.sqrt (σ ^ 2 * Q * ell)) ^ 2 ≤
        81 / 4 * R ^ 2 * ell
  have hsum : Real.sqrt (R ^ 2 / 2 + σ ^ 2 * Q / 2 + σ ^ 2 * a ^ 2 * ell / 2 +
      4 * (σ ^ 2 * Q * ell)) + 2 * Real.sqrt (σ ^ 2 * Q * ell) ≤
        (9 / 2 : ℝ) * R * Real.sqrt ell := by linarith
  have hh := sq_le_sq₀ (by positivity) (by positivity) |>.mpr hsum
  nlinarith

end TimeUniformSGD
