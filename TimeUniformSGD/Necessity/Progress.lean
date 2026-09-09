import TimeUniformSGD.Necessity.ZeroNoiseWitness
import TimeUniformSGD.Necessity.Obstructions

namespace TimeUniformSGD
set_option autoImplicit false
universe uE uΩ uSeed
open MeasureTheory

theorem quadratic_zeroNoise_lower {lam R : ℝ} (hlam : 0 < lam) (hR : 0 ≤ R)
    (η : Schedule) (hη : NonnegativeSchedule η) (n : ℕ)
    (hsmall : lam * stepMass η n ≤ 1 / 2) :
    R / 2 ≤ quadraticIterate η (fun _ => 0) lam R n := by
  have hb : ∀ t : ℕ, t ≤ n → R * (1 - lam * stepMass η t) ≤
      quadraticIterate η (fun _ => 0) lam R t := by
    intro t
    induction t with
    | zero => intro _; simp [quadraticIterate]
    | succ t ih =>
      intro ht
      have he : η t ≤ stepMass η n :=
        Finset.single_le_sum (fun k _ => hη k) (Finset.mem_range.mpr (by omega))
      have hc : 0 ≤ 1 - lam * η t := by
        have := (mul_le_mul_of_nonneg_left he hlam.le).trans hsmall
        linarith
      have hh := mul_le_mul_of_nonneg_left (ih (by omega)) hc
      have hp := mul_nonneg (mul_nonneg hR (mul_nonneg hlam.le (hη t)))
        (mul_nonneg hlam.le (stepMass_nonneg η hη t))
      rw [stepMass_succ, quadraticIterate]
      nlinarith only [hh, hp]
  have := hb n le_rfl
  nlinarith only [this, mul_le_mul_of_nonneg_left hsmall hR]

theorem validBoundary_zeroNoise_quadratic {L R σ lam initial α : ℝ}
    (hL : 0 < L) (hlam : 0 < lam) (hlamL : lam ≤ L) (hinitial : |initial| ≤ R)
    (η : Schedule) (hη : NonnegativeSchedule η) (b : Boundary) (hα0 : 0 ≤ α) (hα : α < 1)
    (hb : ValidBoundary.{uE,uΩ,uSeed} L R σ η α b) (n : ℕ+)
    (hsmall : lam * stepMass η n ≤ 1 / 2) :
    quadraticObjective lam (quadraticIterate η (fun _ => 0) lam initial n) ≤ b n := by
  have hm := marginalFlatTransfer_proved (ULift.{uΩ} Unit) (Measure.dirac (ULift.up ()))
    L lam hL hlam hlamL η (fun _ _ => 0) hη (fun _ => measurable_const)
    initial (b n) α n hsmall
  have hc : ∀ a : ℝ, 0 < a → ENNReal.ofReal (1-α) ≤
      (Measure.dirac (ULift.up () : ULift.{uΩ} Unit))
        {ω | flatObjective lam a (flatIterate η (fun _ => 0) lam a initial n) ≤ b n} := by
    intro a ha
    have hh := validBoundary_zeroNoise_flat hlam hlamL ha hinitial η b hα hb n
    simp only [hh, Set.setOf_true, measure_univ]
    exact ENNReal.ofReal_le_one.mpr (by linarith)
  have hh := hm hc
  by_contra hn
  simp only [hn, Set.setOf_false, measure_empty] at hh
  exact not_le_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hα)) hh

theorem progressObstruction_proved : ProgressObstructionStatement.{uE,uΩ,uSeed} := by
  intro h L R σ α η b B n₀ hh n
  obtain ⟨hL,hR,hσ,hα,hα1,hh,hη,hb,hB,henv⟩ := hh
  let c := if stepMass η n = 0 then L else min L (1 / stepMass η n)
  have hc : 0 < c := by
    dsimp only [c]
    split_ifs with hz
    · exact hL
    · exact lt_min hL (one_div_pos.mpr (lt_of_le_of_ne (stepMass_nonneg η hη n) (Ne.symm hz)))
  have hcL : c ≤ L := by dsimp only [c]; split_ifs <;> simp
  have hcs : c * stepMass η n ≤ 1 := by
    dsimp only [c]
    split_ifs with hz
    · simp [hz]
    · calc
        _ ≤ (1 / stepMass η n) * stepMass η n :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (stepMass_nonneg η hη n)
        _ = 1 := by field_simp
  have hlam : 0 < c / 2 := by positivity
  have hlamL : c / 2 ≤ L := by linarith
  have hs : (c/2) * stepMass η n ≤ 1/2 := by linarith
  have hq := validBoundary_zeroNoise_quadratic hL hlam hlamL
    (show |R| ≤ R by rw [abs_of_pos hR]) η hη b hα.le hα1 hb n hs
  have hy := quadratic_zeroNoise_lower hlam hR.le η hη n hs
  change R ^ 2 / 16 * c ≤ b n
  dsimp only [quadraticObjective] at hq
  have hsq : R ^ 2 / 4 ≤ (quadraticIterate η (fun _ => 0) (c/2) R n) ^ 2 := by nlinarith
  nlinarith only [hq, mul_le_mul_of_nonneg_left hsq hc.le]

end TimeUniformSGD
