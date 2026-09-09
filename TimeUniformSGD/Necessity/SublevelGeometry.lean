import TimeUniformSGD.Necessity.FlatObjective
import Mathlib.Tactic.Linarith

namespace TimeUniformSGD

set_option autoImplicit false

noncomputable def fixedWitnessObjective (L R y : ℝ) : ℝ :=
  L / 4 * (Real.sqrt (R ^ 2 + y ^ 2) - R) ^ 2

noncomputable def sublevelRadiusSq (L R u : ℝ) : ℝ :=
  4 * R * Real.sqrt (u / L) + 4 * u / L
/-- Exact inverse sublevel identity used for the fixed witness. -/
def SublevelRadiusStatement : Prop :=
  ∀ L R : ℝ, 0 < L → 0 < R → ∀ u : ℝ, 0 ≤ u → ∀ y : ℝ,
    (fixedWitnessObjective L R y ≤ u ↔ |y| ^ 2 ≤ sublevelRadiusSq L R u)

/-- The explicit derivative estimate in lem:geometry-phi. -/
def FixedWitnessDerivativeStatement : Prop :=
  ∀ L R : ℝ, 0 < L → 0 < R → ∀ y : ℝ,
    |deriv (fixedWitnessObjective L R) y| ≤ L * |y| ^ 3 / (4 * R ^ 2)

/-- The exact inverse sublevel identity, including the endpoint u = 0. -/
theorem fixedWitness_sublevel_iff (L R u y : ℝ) (hL : 0 < L) (hR : 0 < R)
    (hu : 0 ≤ u) :
    fixedWitnessObjective L R y ≤ u ↔ |y| ^ 2 ≤ sublevelRadiusSq L R u := by
  let a := Real.sqrt (R ^ 2 + y ^ 2)
  let b := Real.sqrt (u / L)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = R ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = u / L := Real.sq_sqrt (div_nonneg hu hL.le)
  have haR : R ≤ a := by nlinarith [sq_nonneg y]
  have hdiff : 0 ≤ a - R := sub_nonneg.mpr haR
  have hsum : 0 ≤ R + 2 * b := by positivity
  have hfirst : fixedWitnessObjective L R y ≤ u ↔ (a - R) ^ 2 ≤ 4 * u / L := by
    unfold fixedWitnessObjective
    rw [le_div_iff₀ hL]
    dsimp [a]
    constructor <;> intro h <;> nlinarith
  have hsecond : (a - R) ^ 2 ≤ 4 * u / L ↔ a ≤ R + 2 * b := by
    rw [mul_div_assoc]
    have hs := sq_le_sq₀ hdiff (show 0 ≤ 2 * b by positivity)
    constructor <;> intro h
    · have hh : (a - R) ^ 2 ≤ (2 * b) ^ 2 := by nlinarith [hb2]
      have := hs.mp hh
      linarith
    · have hh : a - R ≤ 2 * b := by linarith
      have := hs.mpr hh
      nlinarith [hb2]
  have hthird : a ≤ R + 2 * b ↔ |y| ^ 2 ≤ sublevelRadiusSq L R u := by
    rw [← sq_le_sq₀ ha hsum]
    simp only [sublevelRadiusSq, sq_abs, mul_div_assoc]
    dsimp only [b] at hb2 ⊢
    constructor <;> intro h <;> nlinarith [ha2, hb2]
  exact hfirst.trans (hsecond.trans hthird)

theorem sublevelRadius_proved : SublevelRadiusStatement := by
  intro L R hL hR u hu y
  exact fixedWitness_sublevel_iff L R u y hL hR hu

/-- Local scalar algebra underlying the corrected tolerance lemma (G6).
The eventual envelope argument is a separate obligation. -/
theorem sublevelRadiusSq_bounds (L R u : ℝ) (hL : 0 < L) (hR : 0 < R)
    (hu : 0 ≤ u) (hsmall : u ≤ L * R ^ 2) :
    16 * R ^ 2 * u / L ≤ (sublevelRadiusSq L R u) ^ 2 ∧
      (sublevelRadiusSq L R u) ^ 2 ≤ 64 * R ^ 2 * u / L := by
  let b := Real.sqrt (u / L)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 = u / L := Real.sq_sqrt (div_nonneg hu hL.le)
  have hbR : b ≤ R := by
    have hd : u / L ≤ R ^ 2 := (div_le_iff₀ hL).mpr (by nlinarith [hsmall])
    nlinarith
  have hbr : b ^ 2 ≤ R * b := by nlinarith
  have he : sublevelRadiusSq L R u = 4 * R * b + 4 * b ^ 2 := by
    simp only [sublevelRadiusSq, hb2, b]; ring
  have hlo : 4 * R * b ≤ sublevelRadiusSq L R u := by rw [he]; nlinarith
  have hup : sublevelRadiusSq L R u ≤ 8 * R * b := by rw [he]; nlinarith
  have hnonneg : 0 ≤ sublevelRadiusSq L R u := le_trans (by positivity) hlo
  have hl := (sq_le_sq₀ (show 0 ≤ 4 * R * b by positivity) hnonneg).mpr hlo
  have hh := (sq_le_sq₀ hnonneg (show 0 ≤ 8 * R * b by positivity)).mpr hup
  constructor
  · calc
      _ = (4 * R * b) ^ 2 := by rw [mul_pow, mul_pow, hb2]; ring
      _ ≤ _ := hl
  · calc
      _ ≤ (8 * R * b) ^ 2 := hh
      _ = _ := by rw [mul_pow, mul_pow, hb2]; ring

theorem fixedWitness_eq_flat (L R : ℝ) : fixedWitnessObjective L R = flatObjective (L / 2) R := by
  funext y
  unfold fixedWitnessObjective flatObjective
  ring

theorem flat_deriv_cubic (lam : ℝ) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    deriv (flatObjective lam a) y =
      lam * y ^ 3 / (Real.sqrt (a ^ 2 + y ^ 2) * (Real.sqrt (a ^ 2 + y ^ 2) + a)) := by
  rw [flat_deriv lam ha]
  have hs := Real.sq_sqrt (show 0 ≤ a ^ 2 + y ^ 2 by positivity)
  have hp := flat_sqrt_pos ha y
  unfold flatSlope
  field_simp
  <;> nlinarith [congrArg (fun z : ℝ => lam * y * z) hs]

theorem fixedWitnessDerivative_proved : FixedWitnessDerivativeStatement := by
  intro L R hL hR y
  rw [fixedWitness_eq_flat, flat_deriv_cubic (L / 2) hR]
  have hp := flat_sqrt_pos hR y
  have hb := (flat_sqrt_bounds hR y).1
  rw [abs_div, abs_mul, abs_of_pos (show 0 < L / 2 by positivity), abs_pow,
    abs_of_pos (show 0 < Real.sqrt (R ^ 2 + y ^ 2) * (Real.sqrt (R ^ 2 + y ^ 2) + R) by positivity)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hden : 2 * R ^ 2 ≤ Real.sqrt (R ^ 2 + y ^ 2) * (Real.sqrt (R ^ 2 + y ^ 2) + R) := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hden (show 0 ≤ L * |y| ^ 3 by positivity)
  nlinarith only [hm]

def FixedWitnessGeometryStatement : Prop :=
  ∀ L R : ℝ, 0 < L → 0 < R →
    Differentiable ℝ (fixedWitnessObjective L R) ∧ ConvexOn ℝ Set.univ (fixedWitnessObjective L R) ∧
    (∀ x y : ℝ, |deriv (fixedWitnessObjective L R) x - deriv (fixedWitnessObjective L R) y| ≤ L * |x - y|) ∧
    (∀ y : ℝ, 0 ≤ fixedWitnessObjective L R y ∧ (fixedWitnessObjective L R y = 0 ↔ y = 0)) ∧
    (∀ μ ε : ℝ, 0 < μ → 0 < ε → ¬ StrongConvexOn (Set.Ioo (-ε) ε) μ (fixedWitnessObjective L R)) ∧
    (∀ μ : ℝ, 0 < μ → ¬ ∀ y : ℝ, 2 * μ * fixedWitnessObjective L R y ≤ (deriv (fixedWitnessObjective L R) y) ^ 2) ∧
    Filter.Tendsto (fun y => fixedWitnessObjective L R y / y ^ 4)
      (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds (L / (16 * R ^ 2))) ∧
    (∀ y : ℝ, |deriv (fixedWitnessObjective L R) y| ≤ L * |y| ^ 3 / (4 * R ^ 2))

theorem fixedWitnessGeometry_proved : FixedWitnessGeometryStatement := by
  intro L R hL hR
  have hg := flatGeometry_proved L (L / 2) R hL (by positivity) (by linarith) hR
  rw [fixedWitness_eq_flat]
  refine ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, ?_, ?_⟩
  · simpa only [show L / 2 / (8 * R ^ 2) = L / (16 * R ^ 2) by ring] using hg.2.2.2.2.2.2.1
  · intro y
    simpa only [fixedWitness_eq_flat] using fixedWitnessDerivative_proved L R hL hR y

end TimeUniformSGD
