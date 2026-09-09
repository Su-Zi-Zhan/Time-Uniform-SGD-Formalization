import TimeUniformSGD.Sufficiency.Schedule
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.LiminfLimsup
import TimeUniformSGD.Probability.GlobalRadius

namespace TimeUniformSGD

set_option autoImplicit false

noncomputable def epochK1 (h : RateProfile) (j₀ : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ j : ℕ, j₀ ≤ j ∧
    v = ((24 * Real.log 2) * (j : ℝ) + 18 * Real.log 2 + 6) / (epochProfile h j) ^ 2}

noncomputable def epochK2 (h : RateProfile) (j₀ : ℕ) (α : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ j : ℕ, j₀ ≤ j ∧ v = 9 * Real.log (1 / α) / (epochProfile h j) ^ 2}

/-- Boundedness, rather than 'sSup is a real', expresses finiteness of these suprema. -/
def EpochConstantsStatement : Prop :=
  ∀ h : RateProfile, AdmissibleProfile h → DyadicSummable h →
    ∀ L R σ : ℝ, 0 < L → 0 < R → 0 < σ → ∀ α : ℝ, 0 < α → α < 1 →
      let j₀ := firstActiveEpoch h L R σ
      BddAbove {v : ℝ | ∃ j : ℕ, j₀ ≤ j ∧
        v = ((24 * Real.log 2) * (j : ℝ) + 18 * Real.log 2 + 6) / (epochProfile h j) ^ 2} ∧
      BddAbove {v : ℝ | ∃ j : ℕ, j₀ ≤ j ∧ v = 9 * Real.log (1 / α) / (epochProfile h j) ^ 2} ∧
      epochK2 h j₀ α = 9 * Real.log (1 / α) / (epochProfile h j₀) ^ 2 ∧
      epochK2 h j₀ α ≤ 9 * Real.log (1 / α)

noncomputable def restartFailure (α : ℝ) (j : ℕ) : ℝ := α / 2 ^ (2 * (j + 1))

/-- Summation over all terminal positions, with the paper's allocated failure probability. -/
def ConfidenceAllocationStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ j₀ : ℕ,
    Summable (fun k : ℕ => (dyadicTime (j₀ + k) : ℝ) * restartFailure α (j₀ + k)) ∧
    (∑' k : ℕ, (dyadicTime (j₀ + k) : ℝ) * restartFailure α (j₀ + k)) ≤ α / 2

open Filter

/-- Summability plus eventual monotonicity yields the exact vanishing epoch factor. -/
theorem summabilityEpoch_proved : SummabilityEpochStatement := by
  intro a ha hmono hsum
  obtain ⟨j0, hj0⟩ := hmono
  let f : ℕ → ℝ := fun j => 1 / a j ^ 2
  have hf : Summable f := (summable_nat_add_iff 1).mp hsum
  have htail := tendsto_sum_nat_add f
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have he := htail.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))
  obtain ⟨N, hN0, hNε⟩ := ((eventually_ge_atTop j0).and he).exists
  refine ⟨2 * N + 1, ?_⟩
  intro j hj
  have hNj : N ≤ j := by omega
  have hcount : (j : ℝ) ≤ 2 * ((j - N : ℕ) : ℝ) := by
    exact_mod_cast (show j ≤ 2 * (j - N) by omega)
  have hs : ((j - N : ℕ) : ℝ) * f j ≤ ∑' k, f (k + N) := by
    calc
      _ = ∑ k ∈ Finset.range (j - N), f j := by simp
      _ ≤ ∑ k ∈ Finset.range (j - N), f (k + N) := by
        apply Finset.sum_le_sum
        intro k hk
        apply one_div_le_one_div_of_le (sq_pos_of_pos (ha (k + N)))
        have hm := hj0 (k + N) j (by omega) (by have := Finset.mem_range.mp hk; omega)
        nlinarith [ha (k + N)]
      _ ≤ ∑' k, f (k + N) :=
        ((summable_nat_add_iff N).mpr hf).sum_le_tsum _ (fun k hk => by dsimp only [f]; positivity)
  have hpos : 0 ≤ f j := by dsimp only [f]; positivity
  have hmul := mul_le_mul_of_nonneg_right hcount hpos
  have hfinal : (j : ℝ) * f j < ε := by linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) / a j ^ 2)]
  simpa only [f, div_eq_mul_inv, one_mul] using hfinal

theorem epochConstants_proved : EpochConstantsStatement := by
  intro h hh hs L R σ hL hR hσ α hα0 hα1
  let j0 := firstActiveEpoch h L R σ
  have hspec := firstActiveEpoch_spec hh hs hL hR hσ
  have hmono : ∀ i j, firstMonotoneEpoch h ≤ i → i ≤ j → epochProfile h i ≤ epochProfile h j :=
    fun i j hi hij => epochProfile_mono hh hi hij
  have hlim := summabilityEpoch_proved (epochProfile h) (epochProfile_pos hh)
    ⟨firstMonotoneEpoch h, hmono⟩ hs
  have hlim0 := (epochProfile_summable hs).tendsto_atTop_zero
  have hlim1 : Tendsto (fun j : ℕ =>
      ((24 * Real.log 2) * (j : ℝ) + 18 * Real.log 2 + 6) / epochProfile h j ^ 2) atTop (nhds 0) := by
    have hl := (hlim.const_mul (24 * Real.log 2)).add (hlim0.const_mul (18 * Real.log 2 + 6))
    convert hl using 1
    · ext j
      ring
    · ring
  have hb1 := hlim1.bddAbove_range
  have hb1' : BddAbove {v : ℝ | ∃ j, j0 ≤ j ∧
      v = ((24 * Real.log 2) * (j : ℝ) + 18 * Real.log 2 + 6) / epochProfile h j ^ 2} := by
    apply hb1.mono
    rintro v ⟨j, hj, rfl⟩
    exact Set.mem_range_self j
  let K := 9 * Real.log (1 / α) / epochProfile h j0 ^ 2
  have hlog : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((le_div_iff₀ hα0).mpr (by linarith))
  have hk (j : ℕ) (hj : j0 ≤ j) : 9 * Real.log (1 / α) / epochProfile h j ^ 2 ≤ K := by
    have h0 := epochProfile_pos hh j0
    have hm := epochProfile_mono hh hspec.1 hj
    apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h0)
    nlinarith
  have hb2 : BddAbove {v : ℝ | ∃ j, j0 ≤ j ∧ v = 9 * Real.log (1 / α) / epochProfile h j ^ 2} := by
    refine ⟨K, ?_⟩
    rintro v ⟨j, hj, rfl⟩
    exact hk j hj
  have heq : epochK2 h j0 α = K := by
    unfold epochK2
    apply le_antisymm
    · refine csSup_le (s := {v : ℝ | ∃ j : ℕ, j0 ≤ j ∧
          v = 9 * Real.log (1 / α) / epochProfile h j ^ 2}) ⟨K, j0, le_rfl, rfl⟩ ?_
      rintro v ⟨j, hj, rfl⟩
      exact hk j hj
    · exact le_csSup hb2 ⟨j0, le_rfl, rfl⟩
  refine ⟨hb1', hb2, heq, ?_⟩
  rw [heq]
  have hp : 1 ≤ epochProfile h j0 := hspec.2.1
  apply (div_le_iff₀ (sq_pos_of_pos (epochProfile_pos hh j0))).mpr
  have hsq : 1 ≤ epochProfile h j0 ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 9 * Real.log (1 / α) by positivity)]

theorem restartFailure_mass_eq (α : ℝ) (j : ℕ) :
    (dyadicTime j : ℝ) * restartFailure α j = (α / 4) * ((1 : ℝ) / 2) ^ j := by
  unfold dyadicTime restartFailure
  rw [Nat.cast_pow, Nat.cast_ofNat, show 2 * (j + 1) = (j + j) + 2 by omega,
    pow_add, pow_add]
  simp only [div_pow, one_pow]
  field_simp
  <;> ring

theorem confidenceAllocation_proved : ConfidenceAllocationStatement := by
  intro α hα0 hα1 j0
  have hs : Summable (fun j => (dyadicTime j : ℝ) * restartFailure α j) := by
    simp_rw [restartFailure_mass_eq]
    exact summable_geometric_two.mul_left (α / 4)
  have hj : Summable (fun k => (dyadicTime (j0 + k) : ℝ) * restartFailure α (j0 + k)) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff j0).mpr hs
  refine ⟨hj, ?_⟩
  simp_rw [restartFailure_mass_eq, pow_add, ← mul_assoc]
  rw [tsum_mul_left, tsum_geometric_two]
  have hp : ((1 : ℝ) / 2) ^ j0 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

theorem schedule_sup_sq_le_energy (η : Schedule) (hη : NonnegativeSchedule η)
    (hs : Summable (fun t => η t ^ 2)) :
    (sSup (Set.range η)) ^ 2 ≤ ∑' t, η t ^ 2 := by
  let Q := ∑' t, η t ^ 2
  have hQ : 0 ≤ Q := tsum_nonneg fun t => sq_nonneg _
  have hu t : η t ≤ Real.sqrt Q := (Real.le_sqrt (hη t) hQ).mpr
    (hs.le_tsum t (fun i hi => sq_nonneg _))
  have hb : BddAbove (Set.range η) := ⟨Real.sqrt Q, by rintro v ⟨t, rfl⟩; exact hu t⟩
  have hsup0 : 0 ≤ sSup (Set.range η) := (hη 0).trans (le_csSup hb (Set.mem_range_self 0))
  have hsup : sSup (Set.range η) ≤ Real.sqrt Q :=
    csSup_le ⟨η 0, Set.mem_range_self 0⟩ (by rintro v ⟨t, rfl⟩; exact hu t)
  have hsq := Real.sq_sqrt hQ
  nlinarith [Real.sqrt_nonneg Q]

theorem dyadic_radius_calibration {h : RateProfile} (hh : AdmissibleProfile h) (hs : DyadicSummable h)
    {L R σ α : ℝ} (hL : 0 < L) (hR : 0 < R) (hσ : 0 < σ)
    (hα0 : 0 < α) (hα1 : α < 1) :
    radiusConstant R σ (∑' t, dyadicSchedule h L R σ t ^ 2)
      (sSup (Set.range (dyadicSchedule h L R σ))) (α / 2) ≤
        (81 / 4 : ℝ) * R ^ 2 * Real.log (4 / α) := by
  have hc := scheduleCalibration_proved h hh hs L R σ hL hR hσ
  have henergy : σ ^ 2 * (∑' t, dyadicSchedule h L R σ t ^ 2) ≤ R ^ 2 := by
    have hm := (le_div_iff₀ (sq_pos_of_pos hσ)).mp hc.2.2.2.2
    nlinarith
  apply radius_calibration hR (tsum_nonneg (fun t => sq_nonneg _)) henergy _ hα0 hα1
  have hmax := schedule_sup_sq_le_energy (dyadicSchedule h L R σ)
    (fun t => (dyadicSchedule_bounds hh hs hL hR hσ t).1) hc.2.2.1
  exact (mul_le_mul_of_nonneg_left hmax (sq_nonneg σ)).trans henergy

end TimeUniformSGD
