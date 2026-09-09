import TimeUniformSGD.Necessity.EpochCeilingProof
import TimeUniformSGD.Necessity.EnergyAmplification

namespace TimeUniformSGD
set_option autoImplicit false
universe uE uΩ uSeed
open Filter

theorem normalizedMass_increment (η : Schedule) (j : ℕ) :
    Real.sqrt 2*normalizedMass η (j+1)-normalizedMass η j =
      epochMass η j/Real.sqrt (dyadicTime j:ℝ) := by
  have hs : 0 < Real.sqrt (dyadicTime j:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast dyadicTime_pos j)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have he : Real.sqrt (dyadicTime (j+1):ℝ) = Real.sqrt 2*Real.sqrt (dyadicTime j:ℝ) := by
    rw [dyadicTime_succ,Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_mul (by norm_num)]
  rw [normalizedMass,normalizedMass,he,epochMass_eq_sub]
  field_simp
  <;> ring

/-- A harmonic barrier for the geometric recurrence. It bounds the entire convolution,
including the finite-prefix term, without an odd-index split. -/
theorem geometric_harmonic_barrier (p a : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C) {m : ℕ} (hm : 4 ≤ m)
    (ha : ∀ j, m ≤ j → 0 < a j) (ham : ∀ j, m ≤ j → a j ≤ a (j+1))
    (hrec : ∀ j, m ≤ j → Real.sqrt 2*p (j+1) ≤ p j+C*a (j+1)/(j:ℝ)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j, m ≤ j → p j ≤ D*a j/(j:ℝ) := by
  let D := max (20*C) (max 0 (p m*(m:ℝ)/a m))
  have hD : 0 ≤ D := (le_max_left 0 _).trans (le_max_right _ _)
  have hDC : 20*C ≤ D := le_max_left _ _
  have hinit : p m*(m:ℝ)/a m ≤ D := (le_max_right 0 _).trans (le_max_right _ _)
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hslo : (4/3:ℝ) ≤ Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  refine ⟨D,hD,?_⟩
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    apply (le_div_iff₀ (by exact_mod_cast (show 0 < m by omega) : (0:ℝ) < m)).mpr
    exact (div_le_iff₀ (ha m le_rfl)).mp hinit
  | succ j hj ih =>
    have hjR : (4:ℝ) ≤ j := by exact_mod_cast hm.trans hj
    have hjp : (0:ℝ) < j := by linarith
    have hj1 : (0:ℝ) < (j+1:ℕ) := by positivity
    have han := (ha (j+1) (by omega)).le
    have hstep : Real.sqrt 2*p (j+1) ≤ (D+C)*a (j+1)/(j:ℝ) := by
      apply (hrec j hj).trans
      have hp := ih.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (ham j hj) hD) hjp.le)
      calc _ ≤ D*a (j+1)/(j:ℝ)+C*a (j+1)/(j:ℝ) := add_le_add hp le_rfl
           _ = _ := by ring
    have hcoef : (D+C)*((j:ℝ)+1) ≤ Real.sqrt 2*D*(j:ℝ) := by
      have hd := mul_le_mul_of_nonneg_right (show D+C ≤ (21/20:ℝ)*D by linarith) (by linarith : 0 ≤ (j:ℝ)+1)
      have hjb := mul_le_mul_of_nonneg_left (show (21/20:ℝ)*((j:ℝ)+1) ≤ (4/3:ℝ)*(j:ℝ) by linarith) hD
      have hsq := mul_le_mul_of_nonneg_right hslo (mul_nonneg hD hjp.le)
      nlinarith only [hd,hjb,hsq]
    apply (mul_le_mul_iff_right₀ hs).mp
    apply hstep.trans
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hjp hj1).mpr
    rw [Nat.cast_add,Nat.cast_one]
    nlinarith only [mul_le_mul_of_nonneg_right hcoef han]

theorem stepUpperBound_proved : StepUpperBoundStatement.{uE,uΩ,uSeed} := by
  intro h L R σ α η b B n₀ hh
  have hc := epochCeiling_proved h L R σ α η b B n₀ hh
  have hl := stepLowerBound_proved h L R σ α η b B n₀ hh
  obtain ⟨hL,hR,hσ,hα,hα1,hprof,hη,hb,hB,henv⟩ := hh
  have hz := (normalQuantile_spec hα hα1).1
  have henv := epochEnvelope_eventually_le_next hprof
  obtain ⟨n₁,hmono⟩ := hprof.2.1
  have hmprof : ∀ᶠ j in atTop, epochProfile h j ≤ epochProfile h (j+1) := by
    filter_upwards [dyadicPNat_tendsto.eventually (eventually_ge_atTop n₁)] with j hj
    exact hmono (dyadicPNat j) (dyadicPNat (j+1)) hj (dyadicTime_mono (Nat.le_succ j))
  have hall := hc.and (henv.and hmprof)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hall.and (eventually_ge_atTop (4:ℕ)))
  have hm4 : 4 ≤ m := (hm m le_rfl).2
  let C := ceilingConstant*(B/σ^2)
  have hC : 0 ≤ C := by have := ceilingConstant_pos; dsimp [C]; positivity
  have hrec : ∀ j, m ≤ j → Real.sqrt 2*normalizedMass η (j+1) ≤
      normalizedMass η j+C*epochProfile h (j+1)/(j:ℝ) := by
    intro j hj
    have hh := (hm j hj).1
    have hs : 0 < Real.sqrt (dyadicTime j:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast dyadicTime_pos j)
    have hjp : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have hg := div_le_div_of_nonneg_right hh.1 hs.le
    have hid : ceilingConstant*(B/σ^2)*(epochEnvelope h j*Real.sqrt (dyadicTime j:ℝ)/(j:ℝ))/Real.sqrt (dyadicTime j:ℝ) =
        C*epochEnvelope h j/(j:ℝ) := by dsimp [C]; field_simp
    rw [hid,← normalizedMass_increment] at hg
    have hu := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh.2.1 hC) hjp.le
    linarith
  obtain ⟨D,hD,hDbound⟩ := geometric_harmonic_barrier (normalizedMass η) (epochProfile h) hC hm4
    (fun j _ => hprof.1 (dyadicPNat j)) (fun j hj => (hm j hj).1.2.2) hrec
  let Cp := D*σ^2/B
  let Cq := 64*Cp/(normalQuantile α)^2
  refine ⟨Cp,Cq,?_⟩
  filter_upwards [hl,eventually_ge_atTop m] with j hjlow hjm
  have hp := hDbound j hjm
  have hprofj := hprof.1 (dyadicPNat j)
  change 0 < epochProfile h j at hprofj
  have hjp : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have heq : Cp*(B/σ^2)*(epochProfile h j/(j:ℝ)) = D*epochProfile h j/(j:ℝ) := by
    dsimp [Cp]
    field_simp
  refine ⟨by rwa [heq],?_⟩
  have hh := hjlow.trans hp
  have hden : 0 < (normalQuantile α)^2*σ^2/(64*B) := by positivity
  have hq : dyadicEnergy η j ≤ (D*epochProfile h j/(j:ℝ))/((normalQuantile α)^2*σ^2/(64*B))*epochProfile h j := by
    have hh' : dyadicEnergy η j/epochProfile h j ≤
        (D*epochProfile h j/(j:ℝ))/((normalQuantile α)^2*σ^2/(64*B)) :=
      (le_div_iff₀ hden).mpr (by nlinarith only [hh])
    exact (div_le_iff₀ hprofj).mp hh'
  convert hq using 1 <;> try rfl
  dsimp [Cq,Cp]
  field_simp
  <;> ring

end TimeUniformSGD
