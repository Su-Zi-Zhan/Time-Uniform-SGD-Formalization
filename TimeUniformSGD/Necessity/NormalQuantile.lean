import TimeUniformSGD.Necessity.GaussianMoments
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

namespace TimeUniformSGD
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

theorem continuous_cdf_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] :
    Continuous (cdf μ) := by
  have he : (cdf μ : ℝ → ℝ) = fun x => ∫ y in Set.Iic x, (1 : ℝ) ∂μ := by
    ext x
    simp [cdf_eq_real, setIntegral_const]
  rw [he]
  apply continuous_iff_continuousAt.mpr
  intro x
  have hc := (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ => (1 : ℝ)) μ).integrableOn
    (s := Set.Iic (x+1)) |>.continuousOn_Iic_primitive_Iic
  exact hc.continuousAt (Iic_mem_nhds (by linarith))

theorem normal_cdf_integral (x : ℝ) :
    cdf (gaussianReal 0 1) x = ∫ y in Set.Iic x, gaussianPDFReal 0 1 y := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 (by norm_num)]
  rw [ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg 0 1))]

theorem normal_cdf_strictMono : StrictMono (cdf (gaussianReal 0 1)) := by
  intro x y hxy
  rw [← sub_pos, normal_cdf_integral, normal_cdf_integral]
  rw [intervalIntegral.integral_Iic_sub_Iic (integrable_gaussianPDFReal 0 1).integrableOn
    (integrable_gaussianPDFReal 0 1).integrableOn]
  refine intervalIntegral.integral_pos hxy ?_ (fun z _ => gaussianPDFReal_nonneg 0 1 z) ?_
  · have hc : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
    exact hc.continuousOn
  · exact ⟨x, ⟨le_rfl, hxy.le⟩, gaussianPDFReal_pos 0 1 x (by norm_num)⟩

theorem normal_cdf_zero : cdf (gaussianReal 0 1) 0 = 1/2 := by
  let μ := gaussianReal 0 1
  letI : NoAtoms μ := noAtoms_gaussianReal (by norm_num)
  have hs : μ.real (Set.Iic 0) = μ.real (Set.Ici 0) := by
    calc
      _ = (μ.map (fun x => -x)).real (Set.Iic 0) := by
        dsimp only [μ]
        rw [gaussianReal_map_neg, neg_zero]
      _ = _ := by
        rw [map_measureReal_apply measurable_neg measurableSet_Iic]
        congr 1
        ext x
        simp
  have he : μ.real (Set.Ioi 0) = μ.real (Set.Ici 0) := measureReal_congr Ioi_ae_eq_Ici
  have hh := probReal_add_probReal_compl (μ := μ) (s := Set.Iic 0) measurableSet_Iic
  rw [Set.compl_Iic] at hh
  rw [cdf_eq_real]
  change μ.real (Set.Iic 0) = 1/2
  linarith

/-- The frozen infimum definition is the unique positive upper standard-normal quantile. -/
theorem normalQuantile_spec {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    0 < normalQuantile α ∧
      cdf (gaussianReal 0 1) (normalQuantile α) = 1 - α/2 ∧
      (∀ z : ℝ, cdf (gaussianReal 0 1) z = 1 - α/2 → z = normalQuantile α) := by
  let μ := gaussianReal 0 1
  letI : NoAtoms μ := noAtoms_gaussianReal (by norm_num)
  have ht : (1-α/2 : ℝ) < 1 := by linarith
  have he := (tendsto_cdf_atTop μ).eventually (lt_mem_nhds ht)
  obtain ⟨z, hz⟩ := intermediate_value_univ₂_eventually₁
    (continuous_cdf_of_noAtoms μ) continuous_const
    (a := 0) (by change cdf (gaussianReal 0 1) 0 ≤ 1-α/2; rw [normal_cdf_zero]; linarith)
    (he.mono fun x hx => hx.le)
  have hset : {x : ℝ | 1-α/2 ≤ (gaussianReal 0 1).real (Set.Iic x)} = Set.Ici z := by
    ext x
    rw [Set.mem_setOf_eq, ← cdf_eq_real, ← hz]
    exact normal_cdf_strictMono.le_iff_le
  have hq : normalQuantile α = z := by unfold normalQuantile; rw [hset, csInf_Ici]
  rw [hq]
  refine ⟨?_, hz, fun w hw => normal_cdf_strictMono.injective (hw.trans hz.symm)⟩
  apply normal_cdf_strictMono.lt_iff_lt.mp
  rw [normal_cdf_zero, hz]
  linarith

theorem normal_cdf_neg (r : ℝ) : cdf (gaussianReal 0 1) (-r) = 1 - cdf (gaussianReal 0 1) r := by
  let μ := gaussianReal 0 1
  letI : NoAtoms μ := noAtoms_gaussianReal (by norm_num)
  have hs : μ.real (Set.Iic (-r)) = μ.real (Set.Ici r) := by
    calc
      _ = (μ.map (fun x => -x)).real (Set.Iic (-r)) := by
        dsimp only [μ]
        rw [gaussianReal_map_neg, neg_zero]
      _ = _ := by
        rw [map_measureReal_apply measurable_neg measurableSet_Iic]
        congr 1
        ext x
        simp
  have he : μ.real (Set.Ioi r) = μ.real (Set.Ici r) := measureReal_congr Ioi_ae_eq_Ici
  have hh := probReal_compl_eq_one_sub (μ := μ) (s := Set.Iic r) measurableSet_Iic
  rw [Set.compl_Iic] at hh
  simp only [cdf_eq_real]
  exact hs.trans (he.symm.trans hh)

theorem normal_central_probability {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal 0 1).real {x | |x| ≤ r} = 2 * cdf (gaussianReal 0 1) r - 1 := by
  let μ := gaussianReal 0 1
  letI : NoAtoms μ := noAtoms_gaussianReal (by norm_num)
  have hset : {x : ℝ | |x| ≤ r} = Set.Icc (-r) r := by ext x; simp [abs_le]
  have hdiff : Set.Iic r \ Set.Iic (-r) = Set.Ioc (-r) r := by ext x; simp [and_comm]
  have hh := measureReal_sdiff (μ := μ)
    (Set.Iic_subset_Iic.mpr (show -r ≤ r by linarith)) measurableSet_Iic
  rw [hdiff] at hh
  rw [hset, ← measureReal_congr (μ := μ) (Ioc_ae_eq_Icc (a := -r) (b := r)), hh,
    ← cdf_eq_real, ← cdf_eq_real, normal_cdf_neg]
  ring

theorem normalQuantile_le_of_central_coverage {α r : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hr : 0 ≤ r) (hp : ENNReal.ofReal (1-α) ≤ (gaussianReal 0 1) {x | |x| ≤ r}) :
    normalQuantile α ≤ r := by
  have hh := ENNReal.toReal_mono (measure_ne_top (gaussianReal 0 1) _) hp
  rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ 1-α)] at hh
  change 1-α ≤ (gaussianReal 0 1).real {x | |x| ≤ r} at hh
  rw [normal_central_probability hr] at hh
  apply normal_cdf_strictMono.le_iff_le.mp
  rw [(normalQuantile_spec hα hα1).2.1]
  linarith

theorem gaussian_quadratic_quantile_bound {α lam b : ℝ} {v : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hb : 0 ≤ b) (hv : 0 < v)
    (hp : ENNReal.ofReal (1-α) ≤ (gaussianReal 0 v) {x | lam/2*x^2 ≤ b}) :
    (normalQuantile α)^2 * lam * (v : ℝ) / 2 ≤ b := by
  have hvR : 0 < (v : ℝ) := hv
  have hs : Real.sqrt (v : ℝ)^2 = v := Real.sq_sqrt v.coe_nonneg
  have hm : (gaussianReal 0 1).map (fun x => Real.sqrt (v : ℝ)*x) = gaussianReal 0 v := by
    convert gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt (v : ℝ)) using 1
    congr 1
    · simp
    · ext
      simp [hs]
  rw [← hm, Measure.map_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)] at hp
  let r := Real.sqrt (2*b/(lam*(v:ℝ)))
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = 2*b/(lam*(v:ℝ)) := Real.sq_sqrt (by positivity)
  have hp' : ENNReal.ofReal (1-α) ≤ (gaussianReal 0 1) {x | |x| ≤ r} := by
    apply hp.trans (measure_mono _)
    intro x hx
    change lam/2*(Real.sqrt (v:ℝ)*x)^2 ≤ b at hx
    have hr2' : r^2 * (lam*(v:ℝ)) = 2*b := (eq_div_iff (mul_pos hlam hvR).ne').mp hr2
    have hx2 : x^2 ≤ r^2 := by
      rw [mul_pow, hs] at hx
      nlinarith only [hx, hr2', mul_pos hlam hvR]
    exact (sq_le_sq₀ (abs_nonneg x) hr).mp (by simpa only [sq_abs] using hx2)
  have hz := normalQuantile_le_of_central_coverage hα hα1 hr hp'
  have hz0 := (normalQuantile_spec hα hα1).1
  have hz2 : (normalQuantile α)^2 ≤ r^2 := (sq_le_sq₀ hz0.le hr).mpr hz
  have hh := mul_le_mul_of_nonneg_right hz2 (mul_pos hlam hvR).le
  have hr2' : r^2 * (lam*(v:ℝ)) = 2*b := (eq_div_iff (mul_pos hlam hvR).ne').mp hr2
  nlinarith only [hh,hr2']

end TimeUniformSGD
