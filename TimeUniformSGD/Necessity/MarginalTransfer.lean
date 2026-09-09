import TimeUniformSGD.Necessity.FlatTransfer
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecificLimits.Basic

namespace TimeUniformSGD
set_option autoImplicit false
universe uΩ
open MeasureTheory Filter

/-- Closed half-line coverage passes to a pointwise limit on any measurable probability space.
Tail unions and continuity from above give the closed-event argument directly. -/
theorem closed_halfline_measure_of_pointwise {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (hX : ∀ k, Measurable (X k)) (hlim : ∀ ω, Tendsto (fun k => X k ω) atTop (nhds (Y ω)))
    {p b : ℝ} (hp : ∀ k, ENNReal.ofReal p ≤ μ {ω | X k ω ≤ b}) :
    ENNReal.ofReal p ≤ μ {ω | Y ω ≤ b} := by
  let A : ℕ → Set Ω := fun N => ⋃ k : ℕ, ⋃ (_ : N ≤ k), {ω | X k ω ≤ b}
  have hm N : MeasurableSet (A N) := MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
    measurableSet_le (hX k) measurable_const
  have hmono : Antitone A := by
    intro N M hNM ω hω
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hω
    obtain ⟨hkM, hkω⟩ := Set.mem_iUnion.mp hk
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hNM.trans hkM, hkω⟩⟩
  have hprob : ENNReal.ofReal p ≤ μ (⋂ N, A N) := by
    rw [hmono.measure_iInter (fun N => (hm N).nullMeasurableSet) ⟨0, measure_ne_top μ _⟩]
    refine le_iInf fun N => (hp N).trans (measure_mono ?_)
    intro ω hω
    exact Set.mem_iUnion.mpr ⟨N, Set.mem_iUnion.mpr ⟨le_rfl, hω⟩⟩
  apply hprob.trans (measure_mono _)
  intro ω hω
  by_contra hn
  have he := (hlim ω).eventually (lt_mem_nhds (lt_of_not_ge hn))
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hω N)
  obtain ⟨hkN, hkω⟩ := Set.mem_iUnion.mp hk
  exact not_le_of_gt (hN k hkN) hkω

theorem flatIterate_measurable {Ω : Type*} [MeasurableSpace Ω] (η : Schedule)
    (ζ : ℕ → Ω → ℝ) (hζ : ∀ t, Measurable (ζ t)) (lam initial : ℝ)
    {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Measurable (fun ω => flatIterate η (fun t => ζ t ω) lam a initial n) := by
  have hd : Continuous (deriv (flatObjective lam a)) := by
    have he : deriv (flatObjective lam a) = flatSlope lam a := funext (flat_deriv lam ha)
    rw [he]
    exact continuous_iff_continuousAt.mpr fun y => (flatSlope_hasDerivAt lam ha y).continuousAt
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact ih.sub (((hd.measurable.comp ih).add (hζ n)).const_mul (η n))

def MarginalFlatTransferStatement : Prop :=
  ∀ (Ω : Type uΩ) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
    ∀ L lam : ℝ, 0 < L → 0 < lam → lam ≤ L →
    ∀ (η : Schedule) (ζ : ℕ → Ω → ℝ), NonnegativeSchedule η → (∀ t, Measurable (ζ t)) →
    ∀ (initial b α : ℝ) (n : ℕ+), lam * stepMass η n ≤ 1 / 2 →
      (∀ a : ℝ, 0 < a → ENNReal.ofReal (1 - α) ≤
        μ {ω | flatObjective lam a (flatIterate η (fun t => ζ t ω) lam a initial n) ≤ b}) →
      ENNReal.ofReal (1 - α) ≤ μ {ω | quadraticObjective lam (quadraticIterate η (fun t => ζ t ω) lam initial n) ≤ b}

theorem marginalFlatTransfer_proved : MarginalFlatTransferStatement := by
  intro Ω _ μ _ L lam hL hlam hlamL η ζ hη hζ initial b α n hsmall hcover
  let a : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have ha k : 0 < a k := by dsimp only [a]; positivity
  have ht : Tendsto a atTop (nhdsWithin 0 (Set.Ioi 0)) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall ha⟩
  let X := fun k ω => flatObjective lam (a k) (flatIterate η (fun t => ζ t ω) lam (a k) initial n)
  apply closed_halfline_measure_of_pointwise μ X
    (fun ω => quadraticObjective lam (quadraticIterate η (fun t => ζ t ω) lam initial n))
  · intro k
    have hc : Continuous (flatObjective lam (a k)) :=
      (show Differentiable ℝ (flatObjective lam (a k)) from
        fun y => (flat_hasDerivAt lam (ha k) y).differentiableAt).continuous
    exact hc.measurable.comp
      (flatIterate_measurable η ζ hζ lam initial (ha k) n)
  · intro ω
    exact ((flatTransfer_proved L lam hL hlam hlamL η (fun t => ζ t ω) initial n hη hsmall).2).comp ht
  · exact fun k => hcover (a k) (ha k)

end TimeUniformSGD
