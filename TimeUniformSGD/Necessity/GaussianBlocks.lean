import TimeUniformSGD.Necessity.LinearGaussian
import TimeUniformSGD.Necessity.SubBlocks

namespace TimeUniformSGD
set_option autoImplicit false
universe uΩ
open MeasureTheory ProbabilityTheory
open scoped NNReal

@[implicit_reducible] def coordinateSigma {ι Ω : Type*} (X : ι → Ω → ℝ) (S : Set ι) : MeasurableSpace Ω :=
  ⨆ t ∈ S, MeasurableSpace.comap (X t) inferInstance

theorem coordinateSigma_mono {ι Ω : Type*} (X : ι → Ω → ℝ) {S T : Set ι} (h : S ⊆ T) :
    coordinateSigma X S ≤ coordinateSigma X T :=
  iSup_le fun t => iSup_le fun ht => le_iSup_of_le t (le_iSup_of_le (h ht) le_rfl)

/-- Disjoint coordinate groups are jointly independent, not merely pairwise independent. -/
theorem grouped_coordinate_independent {ι κ Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hX : ∀ t, Measurable (X t)) (hi : iIndepFun X μ)
    (A : κ → Set ι) (hA : Pairwise (fun i j => Disjoint (A i) (A j))) :
    iIndep (fun i => coordinateSigma X (A i)) μ := by
  classical
  rw [iIndep_iff]
  intro S E hE
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hiS ih =>
    have hES : ∀ j ∈ S, MeasurableSet[coordinateSigma X (A j)] (E j) :=
      fun j hj => hE j (Finset.mem_insert_of_mem hj)
    have hdis : Disjoint (A i) {t | ∃ j ∈ S, t ∈ A j} := by
      apply Set.disjoint_left.mpr
      rintro t ht ⟨j,hj,htj⟩
      exact Set.disjoint_left.mp (hA (show i ≠ j by rintro rfl; exact hiS hj)) ht htj
    have hind := indep_iSup_of_disjoint (fun t => (hX t).comap_le) hi.iIndep hdis
    have hme : MeasurableSet[coordinateSigma X {t | ∃ j ∈ S, t ∈ A j}] (⋂ j ∈ S, E j) := by
      apply S.measurableSet_biInter
      intro j hj
      exact (coordinateSigma_mono X (T := {t | ∃ j ∈ S, t ∈ A j}) (fun t ht => ⟨j,hj,ht⟩)) _ (hES j hj)
    rw [Finset.prod_insert hiS,show (⋂ j ∈ insert i S, E j) = E i ∩ ⋂ j ∈ S, E j by ext; simp]
    rw [(Indep_iff _ _ μ).mp hind _ _ (hE i (Finset.mem_insert_self _ _)) hme,ih hES]

noncomputable def gaussianBlockSum (η : Schedule) (S : Finset ℕ) (ω : GaussianSample.{uΩ}) : ℝ :=
  ∑ t ∈ S, η t * gaussianInnovation t ω

noncomputable def gaussianBlockVariance (η : Schedule) (v : ℝ≥0) (S : Finset ℕ) : ℝ≥0 :=
  ∑ t ∈ S, NNReal.mk ((η t)^2) (sq_nonneg _) * v

theorem gaussianBlockSum_measurable (η : Schedule) (S : Finset ℕ) :
    Measurable (gaussianBlockSum.{uΩ} η S) := by
  unfold gaussianBlockSum
  exact Finset.measurable_sum _ (fun t ht => measurable_const.mul (gaussianInnovation_measurable t))

theorem gaussianBlockSum_coordinate_measurable (η : Schedule) (S : Finset ℕ) :
    Measurable[coordinateSigma gaussianInnovation.{uΩ} (S:Set ℕ)] (gaussianBlockSum η S) := by
  unfold gaussianBlockSum
  apply Finset.measurable_sum
  intro t ht
  apply Measurable.const_mul
  exact (comap_measurable (gaussianInnovation t)).mono
    (le_iSup_of_le t (le_iSup_of_le ht le_rfl)) le_rfl

theorem gaussianBlockSum_law (η : Schedule) (v : ℝ≥0) (S : Finset ℕ) :
    HasLaw (gaussianBlockSum.{uΩ} η S) (gaussianReal 0 (gaussianBlockVariance η v S))
      (gaussianSequenceMeasure v) := by
  have hi := (gaussianInnovation_independent.{uΩ} v).comp (fun t x => η t*x)
    (fun t => measurable_const.mul measurable_id)
  apply gaussian_finset_sum_law (gaussianSequenceMeasure v) (fun t ω => η t*gaussianInnovation t ω)
    (fun t => NNReal.mk ((η t)^2) (sq_nonneg _) * v)
    (fun t => measurable_const.mul (gaussianInnovation_measurable t)) hi
  intro t
  convert gaussianReal_const_mul (gaussianInnovation_law v t) (η t) using 1 <;> simp

theorem gaussianBlockSum_independent {κ : Type*} (η : Schedule) (v : ℝ≥0)
    (S : κ → Finset ℕ) (hS : Pairwise (fun i j => Disjoint (S i) (S j))) :
    iIndepFun (fun i => gaussianBlockSum.{uΩ} η (S i)) (gaussianSequenceMeasure v) := by
  have hi := grouped_coordinate_independent (gaussianSequenceMeasure v) gaussianInnovation
    gaussianInnovation_measurable (gaussianInnovation_independent v) (fun i => (S i:Set ℕ))
    (fun i j hij => Finset.disjoint_coe.mpr (hS hij))
  exact iIndep_of_iIndep_of_le hi (fun i => (gaussianBlockSum_coordinate_measurable η (S i)).comap_le)

theorem gaussianBlockVariance_coe (η : Schedule) (v : ℝ≥0) (S : Finset ℕ) :
    (gaussianBlockVariance η v S:ℝ) = (v:ℝ)*∑ t ∈ S, (η t)^2 := by
  simp [gaussianBlockVariance,Finset.mul_sum,mul_comm]

theorem block_variance_lower {η : Schedule} {τ : ℝ} {a z : ℕ}
    (p : GreedyMassPartition η τ a z) (hτ : 0 < τ) (v : ℝ≥0) (k : ℕ) (hk : k < p.count) :
    (v:ℝ)*τ^2 / ((p.cut (k+1)-p.cut k:ℕ):ℝ) ≤
      (gaussianBlockVariance η v (Finset.Ico (p.cut k) (p.cut (k+1))):ℝ) := by
  have hlen : (0:ℝ) < ((p.cut (k+1)-p.cut k:ℕ):ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt (p.strict k hk)
  rw [div_le_iff₀ hlen,gaussianBlockVariance_coe]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico (p.cut k) (p.cut (k+1)))
    (fun _ => (1:ℝ)) η
  simp only [one_mul,one_pow,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one] at hcs
  have hm := p.lower k hk
  have hsq : τ^2 ≤ (∑ t ∈ Finset.Ico (p.cut k) (p.cut (k+1)), η t)^2 := by nlinarith
  have hb := mul_le_mul_of_nonneg_left (hsq.trans hcs) v.coe_nonneg
  nlinarith only [hb]

theorem greedy_blocks_disjoint {η : Schedule} {τ : ℝ} {a z : ℕ}
    (p : GreedyMassPartition η τ a z) :
    Pairwise (fun k l : Fin p.count => Disjoint
      (Finset.Ico (p.cut k) (p.cut (k+1))) (Finset.Ico (p.cut l) (p.cut (l+1)))) := by
  intro k l hkl
  apply Finset.disjoint_left.mpr
  intro t htk htl
  simp only [Finset.mem_Ico] at htk htl
  have hne : (k:ℕ) ≠ l := fun h => hkl (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · have hc := p.cut_mono (Nat.succ_le_of_lt h) l.isLt.le
    simp only [Nat.succ_eq_add_one] at hc
    omega
  · have hc := p.cut_mono (Nat.succ_le_of_lt h) k.isLt.le
    simp only [Nat.succ_eq_add_one] at hc
    omega

end TimeUniformSGD
