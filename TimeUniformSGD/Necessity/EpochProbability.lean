import TimeUniformSGD.Necessity.EpochGrowth

namespace TimeUniformSGD
set_option autoImplicit false
universe uΩ
open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem epoch_average_of_ceiling {h : RateProfile} {σ B H : ℝ} {j : ℕ}
    (hσ : 0 < σ) (hH : 0 < H) (hj : 0 < j) (hceil : epochCeilingMass h σ B j ≤ H) :
    (25/gaussianVarianceFactor)*B*epochEnvelope h j*Real.sqrt (dyadicTime j:ℝ)/(σ^2*H) ≤
      ((Real.log 2/4)*(j:ℝ))/32 := by
  have hθ := gaussianVarianceFactor_bounds.1
  have hγ : 0 < Real.log 2/4 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hjR : (0:ℝ) < j := by exact_mod_cast hj
  have hraw : 800*B*epochEnvelope h j*Real.sqrt (dyadicTime j:ℝ) ≤
      H*(gaussianVarianceFactor*(Real.log 2/4)*σ^2*(j:ℝ)) := by
    apply (div_le_iff₀ (by positivity)).mp
    convert hceil using 1 <;> try rfl
    unfold epochCeilingMass ceilingConstant
    field_simp
    <;> ring
  apply (div_le_iff₀ (by positivity)).mpr
  apply (mul_le_mul_iff_right₀ hθ).mp
  have hid : gaussianVarianceFactor*((25/gaussianVarianceFactor)*B*epochEnvelope h j*Real.sqrt (dyadicTime j:ℝ)) =
      25*B*epochEnvelope h j*Real.sqrt (dyadicTime j:ℝ) := by field_simp
  rw [hid]
  nlinarith only [hraw]

theorem epoch_probability_bound {h : RateProfile} {L R σ B : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hσ : 0 < σ) (hB : 0 < B) (hprof : ∀ n, 0 < h n)
    (η : Schedule) (hη : NonnegativeSchedule η) (b : Boundary) {j : ℕ} (hj : 0 < j)
    (hb : ∀ n : ℕ+, dyadicTime j ≤ (n:ℕ) → (n:ℕ) ≤ dyadicTime (j+1) → b n ≤ epochEpsilon h B j)
    (hmax : ∀ t ∈ Finset.Ico (dyadicTime j) (dyadicTime (j+1)), η t ≤ blockThreshold L R (epochRadius h L R B j)/4)
    (hH : 2*blockThreshold L R (epochRadius h L R B j) ≤ epochMass η j)
    (hceil : epochCeilingMass h σ B j ≤ epochMass η j)
    (hβ4 : (epochRadius h L R B j)^4 ≤ 64*R^2*epochEpsilon h B j/L) :
    (gaussianSequenceMeasure.{uΩ} (fixedGaussianVariance σ)) (fixedGaussianSuccess L R η b) ≤
      ENNReal.ofReal (Real.exp (-(2/5:ℝ)*(epochCeilingMass h σ B j /
        blockThreshold L R (epochRadius h L R B j))*millsFactor (Real.sqrt ((Real.log 2/4)*(j:ℝ))))) := by
  let β := epochRadius h L R B j
  let τ := blockThreshold L R β
  have hβ := epochRadius_pos hprof hL hR hB j
  have hτ : 0 < τ := by dsimp [τ,blockThreshold]; positivity
  have hmass : 0 < epochMass η j := lt_of_lt_of_le (by linarith) hH
  obtain ⟨p⟩ := greedyMassPartition_exists η τ hτ _ _ (dyadicTime_mono (Nat.le_succ j)) hmax
  have hn := blockNoise_proved.{uΩ} L R σ hL hR hσ η hη b (epochEpsilon h B j) β
    (epochEpsilon_pos hprof hB j) hβ (epochRadius_sq hprof hL hR hB j) j hb p
  let v := fun k : Fin p.count => gaussianBlockVariance η (fixedGaussianVariance σ) (Finset.Ico (p.cut k) (p.cut (k+1)))
  let X := fun k : Fin p.count => gaussianBlockSum.{uΩ} η (Finset.Ico (p.cut k) (p.cut (k+1)))
  have hv : ∀ k, 0 < v k := fun k => block_variance_pos p hτ (fixedGaussianVariance_pos hσ) k k.isLt
  have hcnt := p.count_lower_of_mass hτ hH
  have hK : (0:ℝ) < p.count := (show 0 < 2*epochMass η j/(5*τ) by positivity).trans_le hcnt
  have hav := epoch_block_average_bound hL hR hσ hβ p hH hβ4
  have hav' := hav.trans (epoch_average_of_ceiling hσ hmass hj hceil)
  have hs : (∑ k : Fin p.count, (4*β)^2/(v k:ℝ)) =
      16*∑ k ∈ Finset.range p.count, β^2/(gaussianBlockVariance η (fixedGaussianVariance σ)
        (Finset.Ico (p.cut k) (p.cut (k+1))):ℝ) := by
    dsimp [v]
    rw [Fin.sum_univ_eq_sum_range (fun k => (4*β)^2/(gaussianBlockVariance η (fixedGaussianVariance σ)
      (Finset.Ico (p.cut k) (p.cut (k+1))):ℝ)),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  have hγj : 0 < (Real.log 2/4)*(j:ℝ) := by
    have : (0:ℝ) < j := by exact_mod_cast hj
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have havg : (∑ k : Fin p.count, (4*β)^2/(v k:ℝ)) ≤
      (Fintype.card (Fin p.count):ℝ)*(Real.sqrt ((Real.log 2/4)*(j:ℝ)))^2/2 := by
    rw [hs,Real.sq_sqrt hγj.le]
    simp only [Fintype.card_fin]
    have hh := (div_le_iff₀ hK).mp hav'
    nlinarith only [hh]
  have hp := gaussian_product_bound (gaussianSequenceMeasure (fixedGaussianVariance σ)) X v
    (fun k => gaussianBlockSum_measurable η _) hn.1 hn.2.1 hv (Real.sqrt_pos.mpr hγj) hn.2.2.2 havg
  apply hp.trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hc : (2/5:ℝ)*(epochCeilingMass h σ B j/τ) ≤ (p.count:ℝ) := by
    calc _ ≤ (2/5:ℝ)*(epochMass η j/τ) := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hceil hτ.le) (by norm_num)
         _ = 2*epochMass η j/(5*τ) := by ring
         _ ≤ _ := hcnt
  have hf := millsFactor_pos (Real.sqrt_pos.mpr hγj)
  simp only [Fintype.card_fin]
  nlinarith only [mul_le_mul_of_nonneg_right hc hf.le]

end TimeUniformSGD
