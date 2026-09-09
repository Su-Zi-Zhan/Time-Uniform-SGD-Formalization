import TimeUniformSGD.Necessity.BlockNoise

namespace TimeUniformSGD
set_option autoImplicit false
open scoped NNReal

theorem block_variance_pos {η : Schedule} {τ : ℝ} {a z : ℕ}
    (p : GreedyMassPartition η τ a z) (hτ : 0 < τ) {v : ℝ≥0} (hv : 0 < v)
    (k : ℕ) (hk : k < p.count) :
    (0:ℝ) < (gaussianBlockVariance η v (Finset.Ico (p.cut k) (p.cut (k+1))):ℝ) := by
  have hl : (0:ℝ) < ((p.cut (k+1)-p.cut k:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt (p.strict k hk)
  have hvR : (0:ℝ) < v := hv
  exact (show (0:ℝ) < (v:ℝ)*τ^2/((p.cut (k+1)-p.cut k:ℕ):ℝ) by positivity).trans_le
    (block_variance_lower p hτ v k hk)

theorem block_inverse_variance_sum {η : Schedule} {τ : ℝ} {a z : ℕ}
    (p : GreedyMassPartition η τ a z) (hτ : 0 < τ) {v : ℝ≥0} (hv : 0 < v) (β : ℝ) :
    (∑ k ∈ Finset.range p.count, β^2 /
      (gaussianBlockVariance η v (Finset.Ico (p.cut k) (p.cut (k+1))):ℝ)) ≤
        β^2*((z-a:ℕ):ℝ)/((v:ℝ)*τ^2) := by
  have hvR : (0:ℝ) < v := hv
  calc
    _ ≤ ∑ k ∈ Finset.range p.count, β^2*((p.cut (k+1)-p.cut k:ℕ):ℝ)/((v:ℝ)*τ^2) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkp := Finset.mem_range.mp hk
      have hl : (0:ℝ) < ((p.cut (k+1)-p.cut k:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt (p.strict k hkp)
      have hb := (div_le_iff₀ hl).mp (block_variance_lower p hτ v k hkp)
      apply (div_le_div_iff₀ (block_variance_pos p hτ hv k hkp) (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg β)]
    _ = β^2*(∑ k ∈ Finset.range p.count, ((p.cut (k+1)-p.cut k:ℕ):ℝ))/((v:ℝ)*τ^2) := by
      rw [← Finset.sum_div,← Finset.mul_sum]
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left p.length_sum_le (sq_nonneg β)) (by positivity)

theorem block_average_bound {η : Schedule} {τ : ℝ} {a z : ℕ}
    (p : GreedyMassPartition η τ a z) (hτ : 0 < τ) {v : ℝ≥0} (hv : 0 < v) (β : ℝ)
    (hH : 2*τ ≤ ∑ t ∈ Finset.Ico a z, η t) :
    (∑ k ∈ Finset.range p.count, β^2 /
      (gaussianBlockVariance η v (Finset.Ico (p.cut k) (p.cut (k+1))):ℝ)) / (p.count:ℝ) ≤
        5*β^2*((z-a:ℕ):ℝ)/(2*(v:ℝ)*(∑ t ∈ Finset.Ico a z, η t)*τ) := by
  have hmass : 0 < ∑ t ∈ Finset.Ico a z, η t := lt_of_lt_of_le (by linarith) hH
  have hvR : (0:ℝ) < v := hv
  have hcnt := p.count_lower_of_mass hτ hH
  have hK : (0:ℝ) < p.count := (show 0 < 2*(∑ t ∈ Finset.Ico a z, η t)/(5*τ) by positivity).trans_le hcnt
  have hm := (div_le_iff₀ (by positivity : 0 < 5*τ)).mp hcnt
  apply (div_le_iff₀ hK).mpr
  apply (block_inverse_variance_sum p hτ hv β).trans
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hb := mul_le_mul_of_nonneg_left hm (show 0 ≤ β^2*((z-a:ℕ):ℝ)*(v:ℝ)*τ by positivity)
  nlinarith only [hb]

/-- The exact factor 25 in the manuscript, before the factor 16 from the noise tolerance. -/
theorem epoch_block_average_bound {η : Schedule} {L R σ β B hh : ℝ} {j : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hσ : 0 < σ) (hβ : 0 < β)
    (p : GreedyMassPartition η (blockThreshold L R β) (dyadicTime j) (dyadicTime (j+1)))
    (hH : 2*blockThreshold L R β ≤ epochMass η j)
    (hβ4 : β^4 ≤ 64*R^2*(B*hh/Real.sqrt (dyadicTime j:ℝ))/L) :
    (∑ k ∈ Finset.range p.count, β^2 /
      (gaussianBlockVariance η (fixedGaussianVariance σ) (Finset.Ico (p.cut k) (p.cut (k+1))):ℝ)) / (p.count:ℝ) ≤
        (25/gaussianVarianceFactor)*B*hh*Real.sqrt (dyadicTime j:ℝ)/(σ^2*epochMass η j) := by
  have hτ : 0 < blockThreshold L R β := by unfold blockThreshold; positivity
  have hmass : 0 < epochMass η j := lt_of_lt_of_le (by linarith) hH
  have hN : (0:ℝ) < dyadicTime j := by exact_mod_cast dyadicTime_pos j
  have hs : 0 < Real.sqrt (dyadicTime j:ℝ) := Real.sqrt_pos.mpr hN
  have hθ := gaussianVarianceFactor_bounds.1
  have hb := block_average_bound p hτ (fixedGaussianVariance_pos hσ) β hH
  have hlength : dyadicTime (j+1)-dyadicTime j = dyadicTime j := by rw [dyadicTime_succ]; omega
  simp only [hlength] at hb
  apply hb.trans
  change 5*β^2*(dyadicTime j:ℝ)/(2*(gaussianVarianceFactor*σ^2)*epochMass η j*blockThreshold L R β) ≤ _
  have halg : 5*β^2*(dyadicTime j:ℝ)/(2*(gaussianVarianceFactor*σ^2)*epochMass η j*blockThreshold L R β) =
      (25/64:ℝ)*L*(dyadicTime j:ℝ)*β^4/(gaussianVarianceFactor*σ^2*epochMass η j*R^2) := by
    unfold blockThreshold
    field_simp
    <;> ring
  rw [halg]
  have hbound := mul_le_mul_of_nonneg_left hβ4 (show 0 ≤ (25/64:ℝ)*L*(dyadicTime j:ℝ) by positivity)
  apply (div_le_iff₀ (by positivity)).mpr
  have heq : (25/64:ℝ)*L*(dyadicTime j:ℝ)*(64*R^2*(B*hh/Real.sqrt (dyadicTime j:ℝ))/L) =
      ((25/gaussianVarianceFactor)*B*hh*Real.sqrt (dyadicTime j:ℝ)/(σ^2*epochMass η j)) *
        (gaussianVarianceFactor*σ^2*epochMass η j*R^2) := by
    field_simp
    <;> simp only [Real.sq_sqrt hN.le]
    <;> ring
  exact hbound.trans_eq heq

end TimeUniformSGD
