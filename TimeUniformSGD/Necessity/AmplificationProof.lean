import TimeUniformSGD.Necessity.StepUpper

namespace TimeUniformSGD
set_option autoImplicit false
universe uE uΩ uSeed
open Filter

theorem sqrt_two_quadratic_lower (x y : ℝ) :
    (2-Real.sqrt 2)*y^2+(1-Real.sqrt 2)*x^2 ≤ (Real.sqrt 2*y-x)^2 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp := mul_nonneg (Real.sqrt_nonneg 2) (sq_nonneg (y-x))
  nlinarith

theorem discrete_energy_amplification (p Q : ℕ → ℝ) (m J : ℕ) (hmJ : m < J)
    (hp : (p m)^2 ≤ Q m)
    (hinc : ∀ j, m ≤ j → j < J → (Real.sqrt 2*p (j+1)-p j)^2 ≤ Q (j+1)-Q j) :
    (2-Real.sqrt 2)*Q m+(Real.sqrt 2-1)^2*(∑ j ∈ Finset.Ico (m+1) J, (p j)^2) ≤ Q J := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hslo : 1 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hshi : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hfull : ∀ n, m+1 ≤ n → n ≤ J →
      (2-Real.sqrt 2)*Q m+(2-Real.sqrt 2)*(p n)^2+
        (Real.sqrt 2-1)^2*(∑ j ∈ Finset.Ico (m+1) n, (p j)^2) ≤ Q n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro hnJ
      have hh := (sqrt_two_quadratic_lower (p m) (p (m+1))).trans (hinc m le_rfl (by omega))
      have hp' := mul_le_mul_of_nonpos_left hp (show 1-Real.sqrt 2 ≤ 0 by linarith)
      simp only [Finset.Ico_self,Finset.sum_empty,mul_zero,add_zero]
      nlinarith only [hh,hp']
    | succ n hn ih =>
      intro hnJ
      have hi := ih (by omega)
      have hh := (sqrt_two_quadratic_lower (p n) (p (n+1))).trans (hinc n (by omega) (by omega))
      rw [Finset.sum_Ico_succ_top hn]
      have hk : (Real.sqrt 2-1)^2 = 3-2*Real.sqrt 2 := by nlinarith only [hs]
      rw [hk] at hi ⊢
      nlinarith only [hi,hh]
  have hlast := hfull J (by omega) le_rfl
  have hpJ := mul_nonneg (show 0 ≤ 2-Real.sqrt 2 by linarith) (sq_nonneg (p J))
  linarith

theorem normalizedMass_increment_sq (η : Schedule) (j : ℕ) :
    (Real.sqrt 2*normalizedMass η (j+1)-normalizedMass η j)^2 ≤ dyadicEnergy η (j+1)-dyadicEnergy η j := by
  have hN : (0:ℝ) < dyadicTime j := by exact_mod_cast dyadicTime_pos j
  rw [normalizedMass_increment,div_pow,Real.sq_sqrt hN.le]
  apply (div_le_iff₀ hN).mpr
  nlinarith only [epochMass_sq_le η j]

theorem energyAmplification_proved : EnergyAmplificationStatement.{uE,uΩ,uSeed} := by
  intro h L R σ α η b B n₀ hh
  have hl := stepLowerBound_proved h L R σ α η b B n₀ hh
  obtain ⟨hL,hR,hσ,hα,hα1,hprof,hη,hb,hB,henv⟩ := hh
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp hl
  filter_upwards [eventually_ge_atTop m₀] with m hm
  intro J hmJ
  have hd := discrete_energy_amplification (normalizedMass η) (dyadicEnergy η) m J hmJ
    (normalizedMass_sq_le_energy η m) (fun j _ _ => normalizedMass_increment_sq η j)
  let c := (normalQuantile α)^2*σ^2/(64*B)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hsum : c^2*(∑ j ∈ Finset.Ico (m+1) J, (dyadicEnergy η j)^2/(epochProfile h j)^2) ≤
      ∑ j ∈ Finset.Ico (m+1) J, (normalizedMass η j)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hmem := Finset.mem_Ico.mp hj
    have hlow := hm₀ j (by omega)
    have hpro := hprof.1 (dyadicPNat j)
    have hn : 0 ≤ c*(dyadicEnergy η j/epochProfile h j) := mul_nonneg hc
      (div_nonneg (stepEnergy_nonneg η _) hpro.le)
    have hp : 0 ≤ normalizedMass η j := div_nonneg (stepMass_nonneg η hη _) (Real.sqrt_nonneg _)
    have hh := (sq_le_sq₀ hn hp).mpr hlow
    simpa only [mul_pow,div_pow] using hh
  have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg (Real.sqrt 2-1))
  have hc2 : c^2 = (normalQuantile α)^4*σ^4/(2^12*B^2) := by dsimp [c]; ring
  rw [hc2] at hmul
  nlinarith only [hd,hmul]

end TimeUniformSGD
