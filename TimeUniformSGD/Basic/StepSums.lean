import TimeUniformSGD.Basic.Profiles
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

namespace TimeUniformSGD

set_option autoImplicit false

@[simp] theorem stepMass_zero (η : Schedule) : stepMass η 0 = 0 := by simp [stepMass]
@[simp] theorem stepEnergy_zero (η : Schedule) : stepEnergy η 0 = 0 := by simp [stepEnergy]

theorem stepMass_succ (η : Schedule) (n : ℕ) :
    stepMass η (n + 1) = stepMass η n + η n := by simp [stepMass, Finset.sum_range_succ]

theorem stepEnergy_succ (η : Schedule) (n : ℕ) :
    stepEnergy η (n + 1) = stepEnergy η n + (η n) ^ 2 := by
  simp [stepEnergy, Finset.sum_range_succ]

theorem stepMass_nonneg (η : Schedule) (hη : NonnegativeSchedule η) (n : ℕ) :
    0 ≤ stepMass η n := Finset.sum_nonneg (fun t _ => hη t)

theorem stepEnergy_nonneg (η : Schedule) (n : ℕ) : 0 ≤ stepEnergy η n :=
  Finset.sum_nonneg (fun t _ => sq_nonneg (η t))

theorem stepEnergy_mono (η : Schedule) : Monotone (stepEnergy η) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [stepEnergy_succ]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Finite Cauchy--Schwarz; no sign restriction on the steps is necessary. -/
theorem stepMass_sq_le (η : Schedule) (n : ℕ) :
    (stepMass η n) ^ 2 ≤ (n : ℝ) * stepEnergy η n := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1 : ℝ)) η
  simpa [stepMass, stepEnergy] using h

theorem dyadicTime_succ (j : ℕ) : dyadicTime (j + 1) = 2 * dyadicTime j := by
  simp [dyadicTime, pow_succ, Nat.mul_comm]

theorem dyadicTime_pos (j : ℕ) : 0 < dyadicTime j := pow_pos (by decide) j

theorem dyadicTime_mono : Monotone dyadicTime := by
  intro i j hij
  exact Nat.pow_le_pow_right (by decide) hij

theorem epochMass_eq_sub (η : Schedule) (j : ℕ) :
    epochMass η j = stepMass η (dyadicTime (j + 1)) - stepMass η (dyadicTime j) := by
  exact Finset.sum_Ico_eq_sub η (dyadicTime_mono (Nat.le_succ j))

theorem epochEnergy_eq_sub (η : Schedule) (j : ℕ) :
    (∑ t ∈ Finset.Ico (dyadicTime j) (dyadicTime (j + 1)), (η t) ^ 2) =
      dyadicEnergy η (j + 1) - dyadicEnergy η j := by
  exact Finset.sum_Ico_eq_sub (fun t => (η t) ^ 2) (dyadicTime_mono (Nat.le_succ j))

/-- The energy increment inequality opening the energy-amplification proof. -/
theorem epochMass_sq_le (η : Schedule) (j : ℕ) :
    (epochMass η j) ^ 2 ≤ (dyadicTime j : ℝ) *
      (dyadicEnergy η (j + 1) - dyadicEnergy η j) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.Ico (dyadicTime j) (dyadicTime (j + 1))) (fun _ => (1 : ℝ)) η
  have hcard : (Finset.Ico (dyadicTime j) (dyadicTime (j + 1))).card = dyadicTime j := by
    simp [dyadicTime_succ, two_mul]
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard,
    epochMass, epochEnergy_eq_sub] using h

theorem normalizedMass_sq_le_energy (η : Schedule) (j : ℕ) :
    (normalizedMass η j) ^ 2 ≤ dyadicEnergy η j := by
  have hp : (0 : ℝ) < dyadicTime j := by exact_mod_cast dyadicTime_pos j
  rw [normalizedMass, div_pow, Real.sq_sqrt hp.le, div_le_iff₀ hp]
  simpa only [dyadicEnergy, mul_comm] using stepMass_sq_le η (dyadicTime j)

end TimeUniformSGD
