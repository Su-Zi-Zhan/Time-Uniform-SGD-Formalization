import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-! Exhausting past-measurable norm bounds and transferring conditional event estimates.
No regular conditional probability or boundedness premise on the original object is used. -/
namespace TimeUniformSGD

open MeasureTheory
set_option autoImplicit false

variable {Ω E : Type*} {F mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [NormedAddCommGroup E]

def normLocalization (y : Ω → E) (n : ℕ) : Set Ω := {ω | ‖y ω‖ ≤ (n : ℝ)}

noncomputable def localizedObject (y : Ω → E) (n : ℕ) : Ω → E :=
  (normLocalization y n).indicator y

theorem normLocalization_measurable {y : Ω → E} (hy : StronglyMeasurable[F] y) (n : ℕ) :
    MeasurableSet[F] (normLocalization y n) :=
  measurableSet_le hy.norm.measurable measurable_const

theorem normLocalization_mono (y : Ω → E) : Monotone (normLocalization y) := by
  intro n m hnm ω hω
  change ‖y ω‖ ≤ (n : ℝ) at hω
  change ‖y ω‖ ≤ (m : ℝ)
  exact hω.trans (by exact_mod_cast hnm)

theorem normLocalization_exhausts (y : Ω → E) (ω : Ω) : ∃ n, ω ∈ normLocalization y n :=
  exists_nat_ge ‖y ω‖

theorem localizedObject_stronglyMeasurable {y : Ω → E} (hy : StronglyMeasurable[F] y) (n : ℕ) :
    StronglyMeasurable[F] (localizedObject y n) :=
  hy.indicator (normLocalization_measurable hy n)

theorem localizedObject_eq {y : Ω → E} {n : ℕ} {ω : Ω} (hω : ω ∈ normLocalization y n) :
    localizedObject y n ω = y ω := Set.indicator_of_mem hω y

theorem localizedObject_bound (y : Ω → E) (n : ℕ) (ω : Ω) :
    ‖localizedObject y n ω‖ ≤ (n : ℝ) := by
  by_cases hω : ω ∈ normLocalization y n
  · rw [localizedObject_eq hω]
    exact hω
  · simp [localizedObject, Set.indicator_of_notMem hω]

/-- Event agreement on a past-measurable set yields agreement of conditional probabilities there. -/
theorem conditional_event_eq_on {A S T : Set Ω} (hA : MeasurableSet[F] A)
    (hS : MeasurableSet[mΩ] S) (hT : MeasurableSet[mΩ] T)
    (hST : ∀ ω ∈ A, ω ∈ S ↔ ω ∈ T) :
    ∀ᵐ ω ∂μ, ω ∈ A → (μ[S.indicator (fun _ => (1 : ℝ)) | F]) ω =
      (μ[T.indicator (fun _ => (1 : ℝ)) | F]) ω := by
  have hIS : Integrable (S.indicator (fun _ => (1 : ℝ))) μ := (integrable_const 1).indicator hS
  have hIT : Integrable (T.indicator (fun _ => (1 : ℝ))) μ := (integrable_const 1).indicator hT
  have heq : A.indicator (S.indicator (fun _ => (1 : ℝ))) =
      A.indicator (T.indicator (fun _ => (1 : ℝ))) := by
    funext ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      by_cases hs : ω ∈ S
      · have ht : ω ∈ T := (hST ω hω).mp hs
        simp [Set.indicator_of_mem hs, Set.indicator_of_mem ht]
      · have ht : ω ∉ T := by
          intro ht
          exact hs ((hST ω hω).mpr ht)
        simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem ht]
    · simp only [Set.indicator_of_notMem hω]
  have hcS := condExp_indicator (m := F) hIS hA
  have hcT := condExp_indicator (m := F) hIT hA
  rw [heq] at hcS
  filter_upwards [hcS, hcT] with ω hs ht hω
  simp only [Set.indicator_of_mem hω] at hs ht
  exact hs.symm.trans ht

theorem condExp_indicator_mono {A B : Set Ω} (hA : MeasurableSet[mΩ] A)
    (hB : MeasurableSet[mΩ] B) (hAB : A ⊆ B) :
    μ[A.indicator (fun _ => (1 : ℝ)) | F] ≤ᵐ[μ]
      μ[B.indicator (fun _ => (1 : ℝ)) | F] := by
  apply condExp_mono ((integrable_const 1).indicator hA) ((integrable_const 1).indicator hB)
  filter_upwards [] with ω
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hAB hω)]
  · rw [Set.indicator_of_notMem hω]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- A countable past-measurable exhaustion transfers localized conditional indicator estimates. -/
theorem conditional_event_bound_of_localizations {A : ℕ → Set Ω} {S : Set Ω} {T : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet[F] (A n)) (hcover : ∀ ω, ∃ n, ω ∈ A n)
    (hS : MeasurableSet[mΩ] S) (hT : ∀ n, MeasurableSet[mΩ] (T n))
    (hST : ∀ n ω, ω ∈ A n → (ω ∈ S ↔ ω ∈ T n)) (c : ℝ)
    (hlocal : ∀ n, ∀ᵐ ω ∂μ, ω ∈ A n → c ≤ (μ[(T n).indicator (fun _ => (1 : ℝ)) | F]) ω) :
    ∀ᵐ ω ∂μ, c ≤ (μ[S.indicator (fun _ => (1 : ℝ)) | F]) ω := by
  have heq := fun n => conditional_event_eq_on (μ := μ) (hA n) hS (hT n) (hST n)
  filter_upwards [ae_all_iff.mpr hlocal, ae_all_iff.mpr heq] with ω hbound hagree
  obtain ⟨n, hn⟩ := hcover ω
  rw [hagree n hn]
  exact hbound n hn

/-- Conditional union bound in lower-bound form for two measurable events. -/
theorem conditional_indicator_inter_lower {A B : Set Ω} (hF : F ≤ mΩ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (a b : ℝ)
    (hPA : (fun _ => a) ≤ᵐ[μ] μ[A.indicator (fun _ => (1 : ℝ)) | F])
    (hPB : (fun _ => b) ≤ᵐ[μ] μ[B.indicator (fun _ => (1 : ℝ)) | F]) :
    (fun _ => a + b - 1) ≤ᵐ[μ]
      μ[(A ∩ B).indicator (fun _ => (1 : ℝ)) | F] := by
  let IA := A.indicator (fun _ => (1 : ℝ))
  let IB := B.indicator (fun _ => (1 : ℝ))
  let IAB := (A ∩ B).indicator (fun _ => (1 : ℝ))
  have hIA : Integrable IA μ := (integrable_const 1).indicator hA
  have hIB : Integrable IB μ := (integrable_const 1).indicator hB
  have hIAB : Integrable IAB μ := (integrable_const 1).indicator (hA.inter hB)
  have hleftI : Integrable (fun ω => IA ω + IB ω - 1) μ :=
    (hIA.add hIB).sub (integrable_const 1)
  have hpoint : (fun ω => IA ω + IB ω - 1) ≤ᵐ[μ] IAB :=
    Filter.Eventually.of_forall fun ω => by
      by_cases hωA : ω ∈ A <;> by_cases hωB : ω ∈ B <;>
        simp [IA, IB, IAB, hωA, hωB]
  have hmono := condExp_mono (m := F) hleftI hIAB hpoint
  have hadd := condExp_add hIA hIB F
  have hsub := condExp_sub (hIA.add hIB) (integrable_const 1) F
  filter_upwards [hPA, hPB, hmono, hadd, hsub] with ω hpa hpb hm ha hs
  change μ[IA + IB - (fun _ => (1 : ℝ)) | F] ω ≤ μ[IAB | F] ω at hm
  simp only [IA, IB, Pi.add_apply, Pi.sub_apply, condExp_const hF] at ha hs
  rw [hs, ha] at hm
  simpa only [IA, IB, IAB] using (show a + b - 1 ≤ μ[IAB | F] ω by linarith)

end TimeUniformSGD
