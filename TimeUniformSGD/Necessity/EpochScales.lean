import TimeUniformSGD.Necessity.BlockAverages
import TimeUniformSGD.Necessity.DiminishingSteps

namespace TimeUniformSGD
set_option autoImplicit false
universe uE uΩ uSeed
open Filter

noncomputable def epochEpsilon (h : RateProfile) (B : ℝ) (j : ℕ) : ℝ :=
  B*epochEnvelope h j/Real.sqrt (dyadicTime j:ℝ)

noncomputable def epochRadius (h : RateProfile) (L R B : ℝ) (j : ℕ) : ℝ :=
  Real.sqrt (sublevelRadiusSq L R (epochEpsilon h B j))

noncomputable def dyadicQuarter (j : ℕ) : ℝ := Real.sqrt (Real.sqrt (dyadicTime j:ℝ))

noncomputable def epochCeilingMass (h : RateProfile) (σ B : ℝ) (j : ℕ) : ℝ :=
  ceilingConstant*(B/σ^2)*(epochEnvelope h j*Real.sqrt (dyadicTime j:ℝ)/(j:ℝ))

theorem ceilingConstant_pos : 0 < ceilingConstant := by
  have hθ := gaussianVarianceFactor_bounds.1
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold ceilingConstant
  positivity

theorem dyadicQuarter_pos (j : ℕ) : 0 < dyadicQuarter j := by
  apply Real.sqrt_pos.mpr
  exact Real.sqrt_pos.mpr (by exact_mod_cast dyadicTime_pos j)

theorem dyadicQuarter_sq (j : ℕ) : (dyadicQuarter j)^2 = Real.sqrt (dyadicTime j:ℝ) :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

theorem epochEpsilon_pos {h : RateProfile} (hh : ∀ n, 0 < h n) {B : ℝ} (hB : 0 < B) (j : ℕ) :
    0 < epochEpsilon h B j := by
  have he := epochEnvelope_pos hh j
  have hs : 0 < Real.sqrt (dyadicTime j:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast dyadicTime_pos j)
  unfold epochEpsilon
  positivity

theorem epochRadius_pos {h : RateProfile} (hh : ∀ n, 0 < h n) {L R B : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hB : 0 < B) (j : ℕ) : 0 < epochRadius h L R B j := by
  have he := epochEpsilon_pos hh hB j
  unfold epochRadius sublevelRadiusSq
  positivity

theorem epochRadius_sq {h : RateProfile} (hh : ∀ n, 0 < h n) {L R B : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hB : 0 < B) (j : ℕ) :
    (epochRadius h L R B j)^2 = sublevelRadiusSq L R (epochEpsilon h B j) := by
  have he := epochEpsilon_pos hh hB j
  apply Real.sq_sqrt
  unfold sublevelRadiusSq
  positivity

theorem epochRadius_sq_tendsto_zero {h : RateProfile} (hh : AdmissibleProfile h) {L R B : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hB : 0 < B) :
    Tendsto (fun j => (epochRadius h L R B j)^2) atTop (nhds 0) := by
  have he : Tendsto (epochEpsilon h B) atTop (nhds 0) := by
    change Tendsto (fun j => B*epochEnvelope h j/Real.sqrt (dyadicTime j:ℝ)) atTop (nhds 0)
    simpa only [mul_zero,mul_div_assoc] using (epochEnvelope_rate_tendsto_zero hh).const_mul B
  have hc : Continuous (sublevelRadiusSq L R) := by unfold sublevelRadiusSq; fun_prop
  have ht := hc.continuousAt.tendsto.comp he
  simp_rw [epochRadius_sq hh.1 hL hR hB]
  simpa only [Function.comp_def,sublevelRadiusSq,zero_div,
    Real.sqrt_zero,mul_zero,add_zero] using ht

theorem epochThreshold_eventually_max {h L R σ α η b B n₀}
    (hh : NecessityHypotheses.{uE,uΩ,uSeed} h L R σ α η b B n₀) :
    ∀ᶠ j in atTop, ∀ t ∈ Finset.Ico (dyadicTime j) (dyadicTime (j+1)),
      η t ≤ blockThreshold L R (epochRadius h L R B j)/4 := by
  have hηlim := diminishingSteps_proved h L R σ α η b B n₀ hh
  obtain ⟨hL,hR,hσ,hα,hα1,hprof,hη,hb,hB,henv⟩ := hh
  have hsmall := hηlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  obtain ⟨T,hT⟩ := eventually_atTop.mp hsmall
  have hscale : (0:ℝ) < (8/5:ℝ)*R^2/L := by positivity
  filter_upwards [(epochRadius_sq_tendsto_zero hprof hL hR hB).eventually (gt_mem_nhds hscale),
    eventually_ge_atTop T] with j hj hjT
  intro t ht
  have htj : j ≤ dyadicTime j := (Nat.lt_two_pow_self).le
  have het := (hT t (hjT.trans (htj.trans (Finset.mem_Ico.mp ht).1))).le
  have hβ := epochRadius_pos hprof.1 hL hR hB j
  have hlow : 1 ≤ blockThreshold L R (epochRadius h L R B j)/4 := by
    unfold blockThreshold
    have hh := (lt_div_iff₀ hL).mp hj
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  exact het.trans hlow

theorem epochEnvelope_eventually_pos_lower {h : RateProfile} (hh : AdmissibleProfile h) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c ≤ epochEnvelope h j := by
  obtain ⟨n₀,hmono⟩ := hh.2.1
  refine ⟨h n₀,hh.1 n₀,?_⟩
  filter_upwards [dyadicPNat_tendsto.eventually (eventually_ge_atTop n₀)] with j hj
  exact (hmono n₀ (dyadicPNat j) le_rfl hj).trans (epochProfile_le_epochEnvelope h j)

theorem radius_quarter_lower {L R B c hh β : ℝ} {j : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hB : 0 < B) (hc : 0 < c) (hhc : c ≤ hh)
    (hβ4 : 16*R^2*(B*hh/Real.sqrt (dyadicTime j:ℝ))/L ≤ β^4) :
    4*R*Real.sqrt (B*c/L) ≤ β^2*dyadicQuarter j := by
  have hs : 0 < Real.sqrt (dyadicTime j:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast dyadicTime_pos j)
  have hq := dyadicQuarter_pos j
  have hbase : 0 ≤ 4*R*Real.sqrt (B*c/L) := by positivity
  have hb : 16*R^2*B*hh/L ≤ β^4*Real.sqrt (dyadicTime j:ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hβ4 hs.le
    convert hm using 1 <;> try rfl
    field_simp
    <;> ring
  have hc' : 16*R^2*B*c/L ≤ 16*R^2*B*hh/L :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhc (by positivity)) hL.le
  apply (sq_le_sq₀ hbase (by positivity)).mp
  have hid : (4*R*Real.sqrt (B*c/L))^2 = 16*R^2*B*c/L := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  rw [mul_pow (β^2),dyadicQuarter_sq,hid]
  nlinarith only [hc'.trans hb]

theorem ceiling_threshold_lower {h : RateProfile} {L R σ B c : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hσ : 0 < σ) (hB : 0 < B) (hc : 0 < c)
    {j : ℕ} (hj : 0 < j) (hhc : c ≤ epochEnvelope h j)
    (hβ : 0 < epochRadius h L R B j)
    (hβ4 : 16*R^2*epochEpsilon h B j/L ≤ (epochRadius h L R B j)^4) :
    (ceilingConstant*(B/σ^2)*(L/((32/5:ℝ)*R^2))*c*(4*R*Real.sqrt (B*c/L)))*dyadicQuarter j/(j:ℝ) ≤
      epochCeilingMass h σ B j / blockThreshold L R (epochRadius h L R B j) := by
  have hq := dyadicQuarter_pos j
  have hjR : (0:ℝ) < j := by exact_mod_cast hj
  have hbase := radius_quarter_lower hL hR hB hc hhc hβ4
  let A := ceilingConstant*(B/σ^2)*(L/((32/5:ℝ)*R^2))
  have hA : 0 ≤ A := by have := ceilingConstant_pos; dsimp [A]; positivity
  have halg : epochCeilingMass h σ B j / blockThreshold L R (epochRadius h L R B j) =
      A*epochEnvelope h j*((epochRadius h L R B j)^2*dyadicQuarter j)*dyadicQuarter j/(j:ℝ) := by
    dsimp [epochCeilingMass,blockThreshold,A]
    field_simp
    <;> simp only [dyadicQuarter_sq]
    <;> ring
  rw [halg]
  apply div_le_div_of_nonneg_right _ hjR.le
  apply mul_le_mul_of_nonneg_right _ hq.le
  exact mul_le_mul (mul_le_mul_of_nonneg_left hhc hA) hbase (by positivity)
    (mul_nonneg hA (hc.trans_le hhc).le)

end TimeUniformSGD
