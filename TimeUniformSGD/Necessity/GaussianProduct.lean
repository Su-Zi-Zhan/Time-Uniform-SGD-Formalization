import TimeUniformSGD.Necessity.GaussianMills
import TimeUniformSGD.Necessity.GaussianBlocks

namespace TimeUniformSGD
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem half_card_good {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    {γ : ℝ} (hγ : 0 < γ) (hsum : (∑ i, a i) ≤ (Fintype.card ι:ℝ)*γ/2) :
    (Fintype.card ι:ℝ)/2 ≤ ((Finset.univ.filter (fun i => a i ≤ γ)).card:ℝ) := by
  classical
  let G := Finset.univ.filter (fun i => a i ≤ γ)
  let D := Finset.univ.filter (fun i => ¬ a i ≤ γ)
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι) (fun i => a i ≤ γ) a
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι)) (fun i => a i ≤ γ)
  have hbad : (D.card:ℝ)*γ ≤ ∑ i ∈ D, a i := by
    calc _ = ∑ _i ∈ D, γ := by simp
         _ ≤ _ := Finset.sum_le_sum (fun i hi => (lt_of_not_ge (Finset.mem_filter.mp hi).2).le)
  have hgood : 0 ≤ ∑ i ∈ G, a i := Finset.sum_nonneg (fun i _ => ha i)
  have hcR : (G.card:ℝ)+(D.card:ℝ) = (Fintype.card ι:ℝ) := by exact_mod_cast hcard
  change (Fintype.card ι:ℝ)/2 ≤ (G.card:ℝ)
  change (∑ i ∈ G, a i)+(∑ i ∈ D, a i) = ∑ i, a i at hsplit
  nlinarith

noncomputable def millsFactor (x : ℝ) : ℝ :=
  x/(1+x^2)*(1/Real.sqrt (2*Real.pi))*Real.exp (-x^2/2)

theorem millsFactor_pos {x : ℝ} (hx : 0 < x) : 0 < millsFactor x := by
  unfold millsFactor
  positivity

theorem gaussian_central_le_normal {v : ℝ≥0} (hv : 0 < v) {r x : ℝ}
    (hx : 0 ≤ x) (hrv : r^2/(v:ℝ) ≤ x^2) :
    (gaussianReal 0 v).real {y | |y| ≤ r} ≤ 2*cdf (gaussianReal 0 1) x-1 := by
  have hvR : (0:ℝ) < v := hv
  have hs : Real.sqrt (v:ℝ)^2 = v := Real.sq_sqrt v.coe_nonneg
  have hm : (gaussianReal 0 1).map (fun y => Real.sqrt (v:ℝ)*y) = gaussianReal 0 v := by
    convert gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt (v:ℝ)) using 1
    congr 1
    · simp
    · ext; simp [hs]
  rw [← normal_central_probability hx,← hm,map_measureReal_apply (by fun_prop)
    (measurableSet_le (by fun_prop) measurable_const)]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro y hy
  change |Real.sqrt (v:ℝ)*y| ≤ r at hy
  have hr : 0 ≤ r := (abs_nonneg _).trans hy
  have hy2 : (v:ℝ)*y^2 ≤ r^2 := by
    have h := (sq_le_sq₀ (abs_nonneg _) hr).mpr hy
    simpa only [sq_abs,mul_pow,hs] using h
  have hr2 := (div_le_iff₀ hvR).mp hrv
  apply (sq_le_sq₀ (abs_nonneg y) hx).mp
  rw [sq_abs]
  nlinarith

theorem gaussian_constraint_exp_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {v : ℝ≥0} (hlaw : HasLaw X (gaussianReal 0 v) μ)
    (hv : 0 < v) {r x : ℝ} (hx : 0 < x) (hrv : r^2/(v:ℝ) ≤ x^2) :
    μ.real {ω | |X ω| ≤ r} ≤ Real.exp (-2*millsFactor x) := by
  rw [hlaw.measureReal_eq (measurableSet_le (by fun_prop) measurable_const)]
  have hc := gaussian_central_le_normal hv hx.le hrv
  have hm := normal_mills_lower x
  have he := Real.add_one_le_exp (-2*millsFactor x)
  unfold millsFactor at he ⊢
  linarith

/-- Finite joint Gaussian constraints: the common event is contained in every block constraint. -/
theorem gaussian_product_bound {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) (v : ι → ℝ≥0)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 (v i)) μ) (hv : ∀ i, 0 < v i)
    {C : Set Ω} {r x : ℝ} (hx : 0 < x)
    (hC : C ⊆ ⋂ i, {ω | |X i ω| ≤ r})
    (havg : (∑ i, r^2/(v i:ℝ)) ≤ (Fintype.card ι:ℝ)*x^2/2) :
    μ C ≤ ENNReal.ofReal (Real.exp (-(Fintype.card ι:ℝ)*millsFactor x)) := by
  classical
  let G := Finset.univ.filter (fun i => r^2/(v i:ℝ) ≤ x^2)
  have hG := half_card_good (fun i => r^2/(v i:ℝ)) (fun i => by positivity) (sq_pos_of_pos hx) havg
  have hsub : C ⊆ ⋂ i ∈ G, {ω | |X i ω| ≤ r} := by
    intro ω hω
    simp only [Set.mem_iInter,Set.mem_setOf_eq] at hC ⊢
    intro i _
    exact Set.mem_iInter.mp (hC hω) i
  have hprod : μ (⋂ i ∈ G, {ω | |X i ω| ≤ r}) = ∏ i ∈ G, μ {ω | |X i ω| ≤ r} :=
    hi.measure_inter_preimage_eq_mul G (sets := fun _ => {y : ℝ | |y| ≤ r})
      (fun i _ => measurableSet_le (by fun_prop) measurable_const)
  have heq : μ.real (⋂ i ∈ G, {ω | |X i ω| ≤ r}) = ∏ i ∈ G, μ.real {ω | |X i ω| ≤ r} := by
    simp only [measureReal_def,hprod,ENNReal.toReal_prod]
  have hreal : μ.real C ≤ Real.exp (-(Fintype.card ι:ℝ)*millsFactor x) := by
    calc
      _ ≤ μ.real (⋂ i ∈ G, {ω | |X i ω| ≤ r}) := measureReal_mono hsub
      _ = _ := heq
      _ ≤ ∏ _i ∈ G, Real.exp (-2*millsFactor x) := by
        apply Finset.prod_le_prod (fun _ _ => measureReal_nonneg)
        intro i hiG
        exact gaussian_constraint_exp_bound μ (hlaw i) (hv i) hx (Finset.mem_filter.mp hiG).2
      _ = Real.exp ((G.card:ℝ)*(-2*millsFactor x)) := by rw [← Real.exp_sum]; simp
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have hp := (millsFactor_pos hx).le
        change (Fintype.card ι:ℝ)/2 ≤ (G.card:ℝ) at hG
        nlinarith)
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ C)]
  exact ENNReal.ofReal_le_ofReal hreal

end TimeUniformSGD
