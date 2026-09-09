import TimeUniformSGD.Necessity.GaussianBlocks
import TimeUniformSGD.Necessity.FixedGaussian
import TimeUniformSGD.Necessity.EpochEnvelope

namespace TimeUniformSGD
set_option autoImplicit false
universe uE uΩ uSeed
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

noncomputable def blockThreshold (L R β : ℝ) : ℝ := (32/5:ℝ)*R^2/(L*β^2)

theorem fixedGaussian_recursion (L R : ℝ) (η : Schedule) (t : ℕ) (ω : GaussianSample.{uΩ}) :
    fixedGaussianProcess L R η (t+1) ω = fixedGaussianProcess L R η t ω -
      η t * (deriv (fixedWitnessObjective L R) (fixedGaussianProcess L R η t ω) + gaussianInnovation t ω) := by
  rw [fixedWitness_eq_flat]
  rfl

theorem fixedGaussian_block_identity (L R : ℝ) (η : Schedule) (a z : ℕ) (haz : a ≤ z)
    (ω : GaussianSample.{uΩ}) :
    gaussianBlockSum η (Finset.Ico a z) ω = fixedGaussianProcess L R η a ω -
      fixedGaussianProcess L R η z ω -
      ∑ t ∈ Finset.Ico a z, η t * deriv (fixedWitnessObjective L R) (fixedGaussianProcess L R η t ω) := by
  have ht : (∑ t ∈ Finset.Ico a z,
      (fixedGaussianProcess L R η (t+1) ω - fixedGaussianProcess L R η t ω)) =
        fixedGaussianProcess L R η z ω - fixedGaussianProcess L R η a ω := by
    rw [Finset.sum_Ico_eq_sub _ haz,
      Finset.sum_range_sub (fun t => fixedGaussianProcess L R η t ω) z,
      Finset.sum_range_sub (fun t => fixedGaussianProcess L R η t ω) a]
    ring
  have he : (∑ t ∈ Finset.Ico a z,
      (fixedGaussianProcess L R η (t+1) ω - fixedGaussianProcess L R η t ω)) =
      -(∑ t ∈ Finset.Ico a z, η t * deriv (fixedWitnessObjective L R) (fixedGaussianProcess L R η t ω)) -
        gaussianBlockSum η (Finset.Ico a z) ω := by
    simp only [fixedGaussian_recursion,gaussianBlockSum]
    simp only [sub_sub_cancel_left,mul_add,Finset.sum_neg_distrib,Finset.sum_add_distrib]
    ring
  linarith

theorem fixedGaussian_block_noise_bound {L R β : ℝ} (hL : 0 < L) (hR : 0 < R) (hβ : 0 < β)
    {η : Schedule} (hη : NonnegativeSchedule η) {a z : ℕ}
    (p : GreedyMassPartition η (blockThreshold L R β) a z)
    (ω : GaussianSample.{uΩ})
    (hY : ∀ t, a ≤ t → t ≤ z → |fixedGaussianProcess L R η t ω| ≤ β)
    (k : ℕ) (hk : k < p.count) :
    |gaussianBlockSum η (Finset.Ico (p.cut k) (p.cut (k+1))) ω| ≤ 4*β := by
  let S := Finset.Ico (p.cut k) (p.cut (k+1))
  let D := L*β^3/(4*R^2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hgrad : ∀ t ∈ S, |deriv (fixedWitnessObjective L R) (fixedGaussianProcess L R η t ω)| ≤ D := by
    intro t ht
    have hmem := Finset.mem_Ico.mp ht
    have hy := hY t ((p.bounds k hk.le).1.trans hmem.1)
      (hmem.2.le.trans (p.bounds (k+1) hk).2)
    apply (fixedWitnessDerivative_proved L R hL hR _).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hy 3) hL.le) (by positivity)
  have hsum : |∑ t ∈ S, η t * deriv (fixedWitnessObjective L R) (fixedGaussianProcess L R η t ω)| ≤ 2*β := by
    calc
      _ ≤ ∑ t ∈ S, |η t * deriv (fixedWitnessObjective L R) (fixedGaussianProcess L R η t ω)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ S, η t * D := by
        apply Finset.sum_le_sum
        intro t ht
        rw [abs_mul,abs_of_nonneg (hη t)]
        exact mul_le_mul_of_nonneg_left (hgrad t ht) (hη t)
      _ = (∑ t ∈ S, η t)*D := (Finset.sum_mul _ _ _).symm
      _ ≤ (5*blockThreshold L R β/4)*D := mul_le_mul_of_nonneg_right (p.upper k hk) hD
      _ = 2*β := by dsimp [blockThreshold,D]; field_simp; norm_num <;> ring
  rw [fixedGaussian_block_identity L R η _ _ (p.strict k hk).le]
  have hb1 := hY (p.cut k) (p.bounds k hk.le).1 (p.bounds k hk.le).2
  have hb2 := hY (p.cut (k+1)) (p.bounds (k+1) hk).1 (p.bounds (k+1) hk).2
  have ha := abs_sub (fixedGaussianProcess L R η (p.cut k) ω - fixedGaussianProcess L R η (p.cut (k+1)) ω)
    (∑ t ∈ S, η t * deriv (fixedWitnessObjective L R) (fixedGaussianProcess L R η t ω))
  have hb := abs_sub (fixedGaussianProcess L R η (p.cut k) ω) (fixedGaussianProcess L R η (p.cut (k+1)) ω)
  linarith

theorem fixedGaussian_success_radius {L R ε β : ℝ} (hL : 0 < L) (hR : 0 < R)
    (hε : 0 ≤ ε) (hβ : 0 ≤ β) (hβsq : β^2 = sublevelRadiusSq L R ε)
    (η : Schedule) (b : Boundary) {a z : ℕ} (ha : 0 < a)
    (hb : ∀ n : ℕ+, a ≤ (n:ℕ) → (n:ℕ) ≤ z → b n ≤ ε)
    {ω : GaussianSample.{uΩ}} (hω : ω ∈ fixedGaussianSuccess L R η b) :
    ∀ t, a ≤ t → t ≤ z → |fixedGaussianProcess L R η t ω| ≤ β := by
  intro t ht ht'
  let n : ℕ+ := ⟨t,ha.trans_le ht⟩
  have hval := (hω n).trans (hb n ht ht')
  have hr := (fixedWitness_sublevel_iff L R ε _ hL hR hε).mp hval
  change |fixedGaussianProcess L R η t ω|^2 ≤ sublevelRadiusSq L R ε at hr
  nlinarith [abs_nonneg (fixedGaussianProcess L R η t ω)]

def BlockNoiseStatement : Prop :=
  ∀ L R σ : ℝ, 0 < L → 0 < R → 0 < σ → ∀ η : Schedule, NonnegativeSchedule η →
    ∀ (b : Boundary) (ε β : ℝ), 0 < ε → 0 < β → β^2 = sublevelRadiusSq L R ε →
    ∀ j : ℕ, (∀ n : ℕ+, dyadicTime j ≤ (n:ℕ) → (n:ℕ) ≤ dyadicTime (j+1) → b n ≤ ε) →
    ∀ p : GreedyMassPartition η (blockThreshold L R β) (dyadicTime j) (dyadicTime (j+1)),
      iIndepFun (fun k : Fin p.count => gaussianBlockSum.{uΩ} η (Finset.Ico (p.cut k) (p.cut (k+1))))
        (gaussianSequenceMeasure (fixedGaussianVariance σ)) ∧
      (∀ k : Fin p.count, HasLaw (gaussianBlockSum.{uΩ} η (Finset.Ico (p.cut k) (p.cut (k+1))))
        (gaussianReal 0 (gaussianBlockVariance η (fixedGaussianVariance σ) (Finset.Ico (p.cut k) (p.cut (k+1)))))
        (gaussianSequenceMeasure (fixedGaussianVariance σ))) ∧
      (∀ k : Fin p.count, gaussianVarianceFactor*σ^2*(blockThreshold L R β)^2 / ((p.cut (k+1)-p.cut k:ℕ):ℝ) ≤
        (gaussianBlockVariance η (fixedGaussianVariance σ) (Finset.Ico (p.cut k) (p.cut (k+1))):ℝ)) ∧
      fixedGaussianSuccess.{uΩ} L R η b ⊆
        ⋂ k : Fin p.count, {ω : GaussianSample.{uΩ} | |gaussianBlockSum η (Finset.Ico (p.cut k) (p.cut (k+1))) ω| ≤ 4*β}

theorem blockNoise_proved : BlockNoiseStatement.{uΩ} := by
  intro L R σ hL hR hσ η hη b ε β hε hβ hβsq j hb p
  refine ⟨gaussianBlockSum_independent η _ _ (greedy_blocks_disjoint p),
    fun k => gaussianBlockSum_law η _ _,fun k => ?_,?_⟩
  · exact block_variance_lower p (by dsimp [blockThreshold]; positivity) (fixedGaussianVariance σ) k k.isLt
  · intro ω hω
    simp only [Set.mem_iInter,Set.mem_setOf_eq]
    intro k
    exact fixedGaussian_block_noise_bound hL hR hβ hη p ω
      (fixedGaussian_success_radius hL hR hε.le hβ.le hβsq η b (dyadicTime_pos j) hb hω) k k.isLt

end TimeUniformSGD
