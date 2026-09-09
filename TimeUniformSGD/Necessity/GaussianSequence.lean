import TimeUniformSGD.Necessity.GaussianMoments
import TimeUniformSGD.Necessity.LiftedReal
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ConditionalExpectation

namespace TimeUniformSGD
set_option autoImplicit false
universe uΩ uSeed
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- A larger index universe puts the countable product in any prescribed sample universe. -/
abbrev GaussianSample := ULift.{uΩ} ℕ → ℝ

noncomputable def gaussianSequenceMeasure (v : ℝ≥0) : Measure GaussianSample.{uΩ} :=
  Measure.infinitePi (fun _ => gaussianReal 0 v)

instance gaussianSequence_probability (v : ℝ≥0) :
    IsProbabilityMeasure (gaussianSequenceMeasure.{uΩ} v) := by
  unfold gaussianSequenceMeasure
  infer_instance

def gaussianInnovation (t : ℕ) (ω : GaussianSample.{uΩ}) : ℝ := ω (ULift.up t)

theorem gaussianInnovation_measurable (t : ℕ) : Measurable (gaussianInnovation.{uΩ} t) :=
  measurable_pi_apply _

theorem gaussianInnovation_law (v : ℝ≥0) (t : ℕ) :
    HasLaw (gaussianInnovation.{uΩ} t) (gaussianReal 0 v) (gaussianSequenceMeasure v) := by
  exact (measurePreserving_eval_infinitePi (fun _ => gaussianReal 0 v) (ULift.up t)).hasLaw

theorem gaussianInnovation_independent (v : ℝ≥0) :
    iIndepFun gaussianInnovation.{uΩ} (gaussianSequenceMeasure v) := by
  have hi := iIndepFun_infinitePi (P := fun _ : ULift.{uΩ} ℕ => gaussianReal 0 v)
    (X := fun _ x => x) (fun _ => measurable_id)
  exact iIndepFun.precomp (g := (ULift.up : ℕ → ULift.{uΩ} ℕ)) ULift.up_injective hi

def gaussianSeed (t : ℕ) (ω : GaussianSample.{uΩ}) : ULift.{uSeed} ℝ :=
  ULift.up (gaussianInnovation t ω)

theorem gaussianSeed_measurable (t : ℕ) : Measurable (gaussianSeed.{uΩ,uSeed} t) :=
  measurable_up.comp (gaussianInnovation_measurable t)

theorem gaussianSeed_independent (v : ℝ≥0) :
    iIndepFun gaussianSeed.{uΩ,uSeed} (gaussianSequenceMeasure v) :=
  (gaussianInnovation_independent v).comp (fun _ => ULift.up) (fun _ => measurable_up)

def preQueryFiltration {Ω S : Type*} [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    (ξ : ℕ → Ω → S) (hξ : ∀ t, Measurable (ξ t)) : Filtration ℕ mΩ where
  seq t := ⨆ i : Fin t, MeasurableSpace.comap (ξ i) inferInstance
  mono' := by
    intro s t hst
    refine iSup_le fun i => ?_
    exact le_iSup_of_le (⟨i, lt_of_lt_of_le i.isLt hst⟩ : Fin t) le_rfl
  le' t := iSup_le fun i => (hξ i).comap_le

theorem seed_preQuery_measurable {Ω S : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (ξ : ℕ → Ω → S) (hξ : ∀ t, Measurable (ξ t)) (t : ℕ) :
    Measurable[(preQueryFiltration ξ hξ) (t+1)] (ξ t) := by
  exact (comap_measurable (ξ t)).mono
    (le_iSup_of_le (⟨t, Nat.lt_succ_self t⟩ : Fin (t+1)) le_rfl) le_rfl

theorem seed_indep_preQuery {Ω S : Type*} [mS : MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    (ξ : ℕ → Ω → S) (hξ : ∀ t, Measurable (ξ t)) (μ : Measure Ω)
    (hi : iIndepFun ξ μ) (t : ℕ) :
    Indep (MeasurableSpace.comap (ξ t) mS) ((preQueryFiltration ξ hξ) t) μ := by
  have hh := indep_iSup_of_disjoint (fun i => (hξ i).comap_le) hi.iIndep
    (S := {t}) (T := {i | i < t}) (by simp)
  rw [iSup_singleton] at hh
  have he : (⨆ i ∈ {i | i < t}, MeasurableSpace.comap (ξ i) mS) =
      (⨆ i : Fin t, MeasurableSpace.comap (ξ i) mS) := by
    apply le_antisymm
    · exact iSup_le fun i => iSup_le fun hi => le_iSup_of_le (⟨i, hi⟩ : Fin t) le_rfl
    · exact iSup_le fun i => le_iSup_of_le i.val (le_iSup_of_le i.isLt le_rfl)
  rwa [he] at hh

end TimeUniformSGD
