import TimeUniformSGD.Necessity.GaussianWitness

namespace TimeUniformSGD
set_option autoImplicit false
universe uΩ
open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem gaussian_finset_sum_law {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) (v : ι → ℝ≥0)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 (v i)) μ) (S : Finset ι) :
    HasLaw (fun ω => ∑ i ∈ S, X i ω) (gaussianReal 0 (∑ i ∈ S, v i)) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, gaussianReal_zero_var]; exact ⟨by fun_prop, by simp⟩
  | @insert i S hiS ih =>
    have hind := (hi.indepFun_finsetSum_of_notMem hm hiS).symm
    have hfun : (∑ j ∈ S, X j) = (fun ω => ∑ j ∈ S, X j ω) := by ext ω; simp
    rw [hfun] at hind
    have he := gaussianReal_add_gaussianReal_of_indepFun hind (hlaw i).map_eq ih.map_eq
    refine ⟨by fun_prop, ?_⟩
    simp only [Finset.sum_insert hiS]
    simp only [add_zero] at he
    convert he using 1 <;> rfl

theorem prod_one_sub_lower {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ S, a i ≤ ∏ i ∈ S, (1-a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hai := ha i (Finset.mem_insert_self _ _)
    have hS : ∀ j ∈ S, 0 ≤ a j ∧ a j ≤ 1 := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hsum := Finset.sum_nonneg (fun j hj => (hS j hj).1)
    have hh := mul_le_mul_of_nonneg_left (ih hS) (sub_nonneg.mpr hai.2)
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    nlinarith only [hh, mul_nonneg hai.1 hsum]

noncomputable def attenuation (η : Schedule) (lam : ℝ) (s n : ℕ) : ℝ :=
  ∏ t ∈ Finset.Ico s n, (1-lam*η t)

noncomputable def linearNoiseWeight (η : Schedule) (lam : ℝ) (n t : ℕ) : ℝ :=
  η t * attenuation η lam (t+1) n

theorem attenuation_lower {lam : ℝ} (hlam : 0 < lam) (η : Schedule)
    (hη : NonnegativeSchedule η) (n s : ℕ) (hsmall : lam * stepMass η n ≤ 1/2) :
    1/2 ≤ attenuation η lam s n := by
  have ht t (hi : t ∈ Finset.Ico s n) : lam * η t ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun k _ => hη k)
      (Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)) hlam.le).trans hsmall
  have hh := prod_one_sub_lower (Finset.Ico s n) (fun t => lam*η t)
    (fun t hi => ⟨mul_nonneg hlam.le (hη t), (ht t hi).trans (by norm_num)⟩)
  have hm : (∑ t ∈ Finset.Ico s n, lam * η t) ≤ lam * stepMass η n := by
    rw [stepMass, Finset.mul_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun t ht => Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2)
      (fun t _ _ => mul_nonneg hlam.le (hη t))
  change 1/2 ≤ ∏ t ∈ Finset.Ico s n, (1-lam*η t)
  linarith only [hh,hm,hsmall]

theorem quadraticIterate_zero_eq_sum (η ζ : Schedule) (lam : ℝ) (n : ℕ) :
    quadraticIterate η ζ lam 0 n = -∑ t ∈ Finset.range n, linearNoiseWeight η lam n t * ζ t := by
  induction n with
  | zero => simp [quadraticIterate]
  | succ n ih =>
    have hs : (∑ t ∈ Finset.range n, linearNoiseWeight η lam (n+1) t * ζ t) =
        (1-lam*η n) * ∑ t ∈ Finset.range n, linearNoiseWeight η lam n t * ζ t := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      unfold linearNoiseWeight attenuation
      rw [Finset.prod_Ico_succ_top (by have := Finset.mem_range.mp ht; omega)]
      ring
    rw [quadraticIterate, ih, Finset.sum_range_succ, hs]
    simp only [linearNoiseWeight, attenuation, Finset.Ico_self, Finset.prod_empty, mul_one]
    ring

noncomputable def quadraticNoiseVariance (η : Schedule) (lam : ℝ) (v : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  ∑ t ∈ Finset.range n, NNReal.mk ((-linearNoiseWeight η lam n t)^2) (sq_nonneg _) * v

theorem quadraticIterate_gaussian_law (η : Schedule) (lam : ℝ) (v : ℝ≥0) (n : ℕ) :
    HasLaw (fun ω : GaussianSample.{uΩ} => quadraticIterate η (fun t => gaussianInnovation t ω) lam 0 n)
      (gaussianReal 0 (quadraticNoiseVariance η lam v n)) (gaussianSequenceMeasure v) := by
  let X : ℕ → GaussianSample.{uΩ} → ℝ := fun t ω => -linearNoiseWeight η lam n t * gaussianInnovation t ω
  have hm t : Measurable (X t) := (gaussianInnovation_measurable t).const_mul _
  have hi := (gaussianInnovation_independent.{uΩ} v).comp
    (fun t x => -linearNoiseWeight η lam n t * x) (fun _ => measurable_const.mul measurable_id)
  have hl t : HasLaw (X t)
      (gaussianReal 0 (NNReal.mk ((-linearNoiseWeight η lam n t)^2) (sq_nonneg _) * v))
      (gaussianSequenceMeasure v) := by
    simpa only [mul_zero] using gaussianReal_const_mul (gaussianInnovation_law.{uΩ} v t) (-linearNoiseWeight η lam n t)
  have hh := gaussian_finset_sum_law _ X _ hm hi hl (Finset.range n)
  have he : (fun ω : GaussianSample.{uΩ} => quadraticIterate η (fun t => gaussianInnovation t ω) lam 0 n) =
      fun ω => ∑ t ∈ Finset.range n, X t ω := by
    ext ω
    rw [quadraticIterate_zero_eq_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    dsimp only [X]
    ring
  rw [he]
  exact hh

theorem quadraticNoiseVariance_lower {lam : ℝ} (hlam : 0 < lam) (η : Schedule)
    (hη : NonnegativeSchedule η) (v : ℝ≥0) (n : ℕ) (hsmall : lam * stepMass η n ≤ 1/2) :
    (v : ℝ) * stepEnergy η n / 4 ≤ (quadraticNoiseVariance η lam v n : ℝ) := by
  have hw t : η t / 2 ≤ linearNoiseWeight η lam n t := by
    have := mul_le_mul_of_nonneg_left (attenuation_lower hlam η hη n (t+1) hsmall) (hη t)
    dsimp only [linearNoiseWeight]
    linarith only [this]
  have hsq t : (η t)^2 / 4 ≤ (-linearNoiseWeight η lam n t)^2 := by
    have := hw t
    nlinarith [hη t]
  unfold quadraticNoiseVariance stepEnergy
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk]
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_le_sum fun t ht => by
    have := mul_le_mul_of_nonneg_right (hsq t) v.coe_nonneg
    nlinarith only [this]

end TimeUniformSGD
