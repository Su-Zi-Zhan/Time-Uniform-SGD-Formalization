import TimeUniformSGD.Basic.Profiles
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Strong
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace TimeUniformSGD

set_option autoImplicit false

noncomputable def flatObjective (lam a y : ℝ) : ℝ :=
  lam / 2 * (Real.sqrt (a ^ 2 + y ^ 2) - a) ^ 2

noncomputable def quadraticObjective (lam y : ℝ) : ℝ := lam / 2 * y ^ 2
/-- The two approximation inequalities explicitly stated in the flat-family lemma.
The non-PL and local strong-convexity assertions are separate, not implicitly proved here. -/
def FlatApproximationStatement : Prop :=
  ∀ L lam a : ℝ, 0 < L → 0 < lam → lam ≤ L → 0 < a → ∀ y : ℝ,
    |deriv (flatObjective lam a) y - lam * y| ≤ lam * a ∧
    0 ≤ quadraticObjective lam y - flatObjective lam a y ∧
    quadraticObjective lam y - flatObjective lam a y ≤ lam * a * |y|

noncomputable def flatSlope (lam a y : ℝ) : ℝ :=
  lam * y * (1 - a / Real.sqrt (a ^ 2 + y ^ 2))

theorem flat_sqrt_pos {a : ℝ} (ha : 0 < a) (y : ℝ) : 0 < Real.sqrt (a ^ 2 + y ^ 2) :=
  Real.sqrt_pos.mpr (by nlinarith [sq_nonneg y])

theorem flat_sqrt_bounds {a : ℝ} (ha : 0 < a) (y : ℝ) :
    a ≤ Real.sqrt (a ^ 2 + y ^ 2) ∧ |y| ≤ Real.sqrt (a ^ 2 + y ^ 2) ∧
    Real.sqrt (a ^ 2 + y ^ 2) ≤ a + |y| := by
  have hp := (flat_sqrt_pos ha y).le
  have he := Real.sq_sqrt (show 0 ≤ a ^ 2 + y ^ 2 by positivity)
  have hab := sq_abs y
  constructor
  · nlinarith [sq_nonneg y]
  constructor <;> nlinarith [abs_nonneg y]

theorem flat_hasDerivAt (lam : ℝ) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    HasDerivAt (flatObjective lam a) (flatSlope lam a y) y := by
  have hn : a ^ 2 + y ^ 2 ≠ 0 := ne_of_gt (by nlinarith [sq_nonneg y])
  have hd := (((((hasDerivAt_id y).pow 2).const_add (a ^ 2)).sqrt hn).sub_const a).pow 2
  convert hd.const_mul (lam / 2) using 1 <;> try rfl
  dsimp [flatSlope]
  have hp := flat_sqrt_pos ha y
  field_simp
  <;> ring

theorem flat_deriv (lam : ℝ) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    deriv (flatObjective lam a) y = flatSlope lam a y := (flat_hasDerivAt lam ha y).deriv

theorem flatSlope_hasDerivAt (lam : ℝ) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    HasDerivAt (flatSlope lam a)
      (lam * (1 - a ^ 3 / Real.sqrt (a ^ 2 + y ^ 2) ^ 3)) y := by
  have hn : a ^ 2 + y ^ 2 ≠ 0 := ne_of_gt (by nlinarith [sq_nonneg y])
  have hp := flat_sqrt_pos ha y
  have hs := (((hasDerivAt_id y).pow 2).const_add (a ^ 2)).sqrt hn
  have hd := ((hasDerivAt_id y).const_mul lam).sub
    (((hasDerivAt_id y).div hs (ne_of_gt hp)).const_mul (lam * a))
  change HasDerivAt (fun z : ℝ => lam * z - lam * a * (z / Real.sqrt (a ^ 2 + z ^ 2))) _ y at hd
  have he : (fun z : ℝ => lam * z - lam * a * (z / Real.sqrt (a ^ 2 + z ^ 2))) =
      flatSlope lam a := by funext z; unfold flatSlope; ring
  rw [he] at hd
  convert hd using 1 <;> try rfl
  dsimp
  have hsq := Real.sq_sqrt (show 0 ≤ a ^ 2 + y ^ 2 by positivity)
  field_simp
  <;> nlinarith [congrArg (fun z : ℝ => lam * a * z) hsq]

theorem flat_secondDerivative_bounds {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a) (y : ℝ) :
    0 ≤ lam * (1 - a ^ 3 / Real.sqrt (a ^ 2 + y ^ 2) ^ 3) ∧
      lam * (1 - a ^ 3 / Real.sqrt (a ^ 2 + y ^ 2) ^ 3) ≤ lam := by
  have hp := flat_sqrt_pos ha y
  have hle := (flat_sqrt_bounds ha y).1
  have hpow : a ^ 3 ≤ Real.sqrt (a ^ 2 + y ^ 2) ^ 3 := pow_le_pow_left₀ ha.le hle 3
  have hdiv : a ^ 3 / Real.sqrt (a ^ 2 + y ^ 2) ^ 3 ≤ 1 := (div_le_one (by positivity)).mpr hpow
  have hdiv0 : 0 ≤ a ^ 3 / Real.sqrt (a ^ 2 + y ^ 2) ^ 3 := by positivity
  constructor <;> nlinarith

theorem flat_derivative_error {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a) (y : ℝ) :
    |deriv (flatObjective lam a) y - lam * y| ≤ lam * a := by
  rw [flat_deriv lam ha]
  have hp := flat_sqrt_pos ha y
  have hab := (flat_sqrt_bounds ha y).2.1
  have he : flatSlope lam a y - lam * y = -(lam * a * y / Real.sqrt (a ^ 2 + y ^ 2)) := by
    unfold flatSlope
    ring
  rw [he, abs_neg, abs_div, abs_mul, abs_of_pos (mul_pos hlam ha), abs_of_pos hp]
  exact (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left hab (mul_pos hlam ha).le)

theorem flat_quadratic_difference (lam : ℝ) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    quadraticObjective lam y - flatObjective lam a y =
      lam * a * (Real.sqrt (a ^ 2 + y ^ 2) - a) := by
  have hs := Real.sq_sqrt (show 0 ≤ a ^ 2 + y ^ 2 by positivity)
  unfold quadraticObjective flatObjective
  linear_combination -(lam / 2) * hs

theorem flatApproximation_proved : FlatApproximationStatement := by
  intro L lam a hL hlam hlamL ha y
  refine ⟨flat_derivative_error hlam ha y, ?_⟩
  rw [flat_quadratic_difference lam ha]
  have hb := flat_sqrt_bounds ha y
  constructor
  · exact mul_nonneg (mul_pos hlam ha).le (sub_nonneg.mpr hb.1)
  · exact mul_le_mul_of_nonneg_left (by linarith [hb.2.2]) (mul_pos hlam ha).le

theorem flat_convex {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a) :
    ConvexOn ℝ Set.univ (flatObjective lam a) := by
  apply Monotone.convexOn_univ_of_deriv (fun y => (flat_hasDerivAt lam ha y).differentiableAt)
  have he : deriv (flatObjective lam a) = flatSlope lam a := funext (flat_deriv lam ha)
  rw [he]
  apply monotone_of_deriv_nonneg (fun y => (flatSlope_hasDerivAt lam ha y).differentiableAt)
  intro y
  rw [(flatSlope_hasDerivAt lam ha y).deriv]
  exact (flat_secondDerivative_bounds hlam ha y).1

theorem flat_smooth {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a) (x y : ℝ) :
    |deriv (flatObjective lam a) x - deriv (flatObjective lam a) y| ≤ lam * |x - y| := by
  simp only [flat_deriv lam ha]
  have hb (z : ℝ) : ‖deriv (flatSlope lam a) z‖ ≤ lam := by
    rw [(flatSlope_hasDerivAt lam ha z).deriv, Real.norm_eq_abs,
      abs_of_nonneg (flat_secondDerivative_bounds hlam ha z).1]
    exact (flat_secondDerivative_bounds hlam ha z).2
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z (_ : z ∈ Set.univ) => (flatSlope_hasDerivAt lam ha z).differentiableAt)
    (fun z _ => hb z) convex_univ (Set.mem_univ y) (Set.mem_univ x)

theorem flat_zero (lam : ℝ) {a : ℝ} (ha : 0 < a) : flatObjective lam a 0 = 0 := by
  simp [flatObjective, Real.sqrt_sq ha.le]

theorem flat_nonneg {lam a : ℝ} (hlam : 0 < lam) (y : ℝ) : 0 ≤ flatObjective lam a y := by
  unfold flatObjective
  positivity

theorem flat_zero_iff {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a) (y : ℝ) :
    flatObjective lam a y = 0 ↔ y = 0 := by
  constructor
  · intro hy
    have he : Real.sqrt (a ^ 2 + y ^ 2) - a = 0 := by
      have hz := (mul_eq_zero.mp hy).resolve_left (ne_of_gt (show 0 < lam / 2 by positivity))
      exact (sq_eq_zero_iff).mp hz
    have hs := Real.sq_sqrt (show 0 ≤ a ^ 2 + y ^ 2 by positivity)
    nlinarith
  · rintro rfl
    exact flat_zero lam ha

theorem flat_rationalized (lam : ℝ) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    flatObjective lam a y = lam / (2 * (Real.sqrt (a ^ 2 + y ^ 2) + a) ^ 2) * y ^ 4 := by
  have hs := Real.sq_sqrt (show 0 ≤ a ^ 2 + y ^ 2 by positivity)
  have hp := flat_sqrt_pos ha y
  have he : Real.sqrt (a ^ 2 + y ^ 2) - a = y ^ 2 / (Real.sqrt (a ^ 2 + y ^ 2) + a) := by
    apply (eq_div_iff (ne_of_gt (by positivity))).mpr
    nlinarith
  unfold flatObjective
  rw [he]
  field_simp
  <;> ring

theorem flat_quartic_limit (lam : ℝ) {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun y => flatObjective lam a y / y ^ 4)
      (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds (lam / (8 * a ^ 2))) := by
  have hc : ContinuousAt (fun y : ℝ => lam / (2 * (Real.sqrt (a ^ 2 + y ^ 2) + a) ^ 2)) 0 := by
    fun_prop (disch := positivity)
  have hl := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have hlim : Filter.Tendsto (fun y : ℝ => lam / (2 * (Real.sqrt (a ^ 2 + y ^ 2) + a) ^ 2))
      (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds (lam / (8 * a ^ 2))) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq ha.le,
      show 2 * (a + a) ^ 2 = 8 * a ^ 2 by ring] using hl
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy0 : y ≠ 0 := by simpa using hy
  rw [flat_rationalized lam ha]
  field_simp

/-- A positive point arbitrarily near zero where a continuous vanishing quantity is small. -/
theorem exists_small_positive_of_continuous {F : ℝ → ℝ} (hc : ContinuousAt F 0) (h0 : F 0 = 0)
    {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) : ∃ y : ℝ, 0 < y ∧ y < ε ∧ F y < μ := by
  have he : ∀ᶠ y in nhds 0, F y < μ := hc.eventually (gt_mem_nhds (by simpa [h0] using hμ))
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp he
  let y := min δ ε / 2
  have hy : 0 < y := by dsimp only [y]; positivity
  have hyδ : y < δ := by have := min_le_left δ ε; dsimp only [y]; linarith
  have hyε : y < ε := by have := min_le_right δ ε; dsimp only [y]; linarith
  exact ⟨y, hy, hyε, hb (by simpa only [Real.dist_eq, sub_zero, abs_of_pos hy] using hyδ)⟩

theorem flat_no_quadratic_growth {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a)
    {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) :
    ∃ y : ℝ, 0 < y ∧ y < ε ∧ flatObjective lam a y < μ / 2 * y ^ 2 := by
  let F := fun y : ℝ => lam * y ^ 2 / (2 * (Real.sqrt (a ^ 2 + y ^ 2) + a) ^ 2)
  have hc : ContinuousAt F 0 := by dsimp only [F]; fun_prop (disch := positivity)
  obtain ⟨y, hy, hyε, hF⟩ := exists_small_positive_of_continuous hc (by simp [F])
    (show 0 < μ / 2 by positivity) hε
  refine ⟨y, hy, hyε, ?_⟩
  have he : flatObjective lam a y = F y * y ^ 2 := by
    rw [flat_rationalized lam ha]
    dsimp only [F]
    ring
  rw [he]
  exact mul_lt_mul_of_pos_right hF (sq_pos_of_pos hy)

theorem flat_not_stronglyConvex {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a)
    {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) :
    ¬ StrongConvexOn (Set.Ioo (-ε) ε) μ (flatObjective lam a) := by
  intro hc
  obtain ⟨y, hy, hyε, hf⟩ := flat_no_quadratic_growth hlam ha hμ hε
  have hneg : -y ∈ Set.Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  have hpos : y ∈ Set.Ioo (-ε) ε := ⟨by linarith, hyε⟩
  have hh := hc.2 hneg hpos (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have heven : flatObjective lam a (-y) = flatObjective lam a y := by simp [flatObjective]
  have hmid : (1 / 2 : ℝ) • (-y) + (1 / 2 : ℝ) • y = 0 := by simp [smul_eq_mul]
  rw [hmid, flat_zero lam ha, heven] at hh
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at hh
  nlinarith

theorem flat_PL_identity (lam : ℝ) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    (deriv (flatObjective lam a) y) ^ 2 =
      2 * flatObjective lam a y * (lam * y ^ 2 / (a ^ 2 + y ^ 2)) := by
  rw [flat_deriv lam ha]
  have hs := Real.sq_sqrt (show 0 ≤ a ^ 2 + y ^ 2 by positivity)
  have hp := flat_sqrt_pos ha y
  unfold flatSlope flatObjective
  generalize ht : Real.sqrt (a ^ 2 + y ^ 2) = s at *
  rw [← hs]
  field_simp
  <;> ring

theorem flat_not_PL {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a) {μ : ℝ} (hμ : 0 < μ) :
    ¬ ∀ y : ℝ, 2 * μ * flatObjective lam a y ≤ (deriv (flatObjective lam a) y) ^ 2 := by
  intro hPL
  let F := fun y : ℝ => lam * y ^ 2 / (a ^ 2 + y ^ 2)
  have hc : ContinuousAt F 0 := by dsimp only [F]; fun_prop (disch := positivity)
  obtain ⟨y, hy, _, hF⟩ := exists_small_positive_of_continuous hc (by simp [F]) hμ zero_lt_one
  have hp : 0 < flatObjective lam a y := lt_of_le_of_ne (flat_nonneg hlam y)
    (Ne.symm ((flat_zero_iff hlam ha y).not.mpr (ne_of_gt hy)))
  have hh := hPL y
  rw [flat_PL_identity lam ha] at hh
  change _ ≤ 2 * flatObjective lam a y * F y at hh
  nlinarith

theorem flat_quartic_remainder {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a) (y : ℝ) :
    0 ≤ lam / (8 * a ^ 2) * y ^ 4 - flatObjective lam a y ∧
      lam / (8 * a ^ 2) * y ^ 4 - flatObjective lam a y ≤ lam / (16 * a ^ 4) * y ^ 6 := by
  have hs := Real.sq_sqrt (show 0 ≤ a ^ 2 + y ^ 2 by positivity)
  have hp := flat_sqrt_pos ha y
  have hb := (flat_sqrt_bounds ha y).1
  unfold flatObjective
  generalize ht : Real.sqrt (a ^ 2 + y ^ 2) = s at *
  have hy2 : y ^ 2 = (s - a) * (s + a) := by nlinarith
  have he : lam / (8 * a ^ 2) * y ^ 4 - lam / 2 * (s - a) ^ 2 =
      (lam * (s + 3 * a) / (8 * a ^ 2 * (s + a) ^ 3)) * y ^ 6 := by
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, show y ^ 6 = (y ^ 2) ^ 3 by ring, hy2]
    field_simp
    <;> ring
  rw [he]
  constructor
  · positivity
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hsquare : 4 * a ^ 2 ≤ (s + a) ^ 2 := by nlinarith
    have hcube := mul_le_mul_of_nonneg_right hsquare (show 0 ≤ s + a by positivity)
    have hcore : 2 * a ^ 2 * (s + 3 * a) ≤ (s + a) ^ 3 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hcore (show 0 ≤ 8 * lam * a ^ 2 by positivity)
    nlinarith only [hm]

/-- Full geometry: exact smoothness, minimizer, quartic coefficient, and the two failures
of positive-curvature conditions. Only smoothness and the approximation bounds enter transfer. -/
def FlatGeometryStatement : Prop :=
  ∀ L lam a : ℝ, 0 < L → 0 < lam → lam ≤ L → 0 < a →
    Differentiable ℝ (flatObjective lam a) ∧ ConvexOn ℝ Set.univ (flatObjective lam a) ∧
    (∀ x y : ℝ, |deriv (flatObjective lam a) x - deriv (flatObjective lam a) y| ≤ L * |x - y|) ∧
    (∀ y : ℝ, 0 ≤ flatObjective lam a y ∧ (flatObjective lam a y = 0 ↔ y = 0)) ∧
    (∀ μ ε : ℝ, 0 < μ → 0 < ε → ¬ StrongConvexOn (Set.Ioo (-ε) ε) μ (flatObjective lam a)) ∧
    (∀ μ : ℝ, 0 < μ → ¬ ∀ y : ℝ, 2 * μ * flatObjective lam a y ≤ (deriv (flatObjective lam a) y) ^ 2) ∧
    Filter.Tendsto (fun y => flatObjective lam a y / y ^ 4)
      (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds (lam / (8 * a ^ 2))) ∧
    (∀ y : ℝ, |flatObjective lam a y - lam / (8 * a ^ 2) * y ^ 4| ≤
      lam / (16 * a ^ 4) * |y| ^ 6)

theorem flatGeometry_proved : FlatGeometryStatement := by
  intro L lam a hL hlam hlamL ha
  refine ⟨fun y => (flat_hasDerivAt lam ha y).differentiableAt, flat_convex hlam ha,
    fun x y => (flat_smooth hlam ha x y).trans (mul_le_mul_of_nonneg_right hlamL (abs_nonneg _)),
    fun y => ⟨flat_nonneg hlam y, flat_zero_iff hlam ha y⟩,
    fun μ ε hμ hε => flat_not_stronglyConvex hlam ha hμ hε,
    fun μ hμ => flat_not_PL hlam ha hμ, flat_quartic_limit lam ha, fun y => ?_⟩
  have hb := flat_quartic_remainder hlam ha y
  rw [abs_sub_comm, abs_of_nonneg hb.1, (show Even (6 : ℕ) by decide).pow_abs]
  exact hb.2

end TimeUniformSGD
