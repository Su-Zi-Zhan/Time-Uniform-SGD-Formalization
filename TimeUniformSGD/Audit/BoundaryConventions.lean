import TimeUniformSGD.Probability.Coverage
import Mathlib.Tactic.Positivity

namespace TimeUniformSGD

set_option autoImplicit false
universe uE uΩ uSeed

theorem uniformCoverage_mono {L R σ α : ℝ} {η : Schedule} {b c : Boundary}
    (h : UniformCoverage.{uE,uΩ,uSeed} L R σ η α b) (hbc : ∀ n, b n ≤ c n) :
    UniformCoverage.{uE,uΩ,uSeed} L R σ η α c := by
  intro P
  exact (h P).trans (MeasureTheory.measure_mono (fun _ hω n => (hω n).trans (hbc n)))

/-- Strict versus nonnegative boundary codomains do not change eventual rate orders. -/
theorem positive_boundary_padding {L R σ α ε B : ℝ} {η : Schedule}
    {h : RateProfile} {b : Boundary} (hh : ∀ n, 0 < h n) (hb : ∀ n, 0 ≤ b n)
    (hε : 0 < ε) (hc : UniformCoverage.{uE,uΩ,uSeed} L R σ η α b)
    (n₀ : ℕ+) (henv : ∀ n, n₀ ≤ n → b n ≤ B * rateEnvelope h n) :
    ValidBoundary.{uE,uΩ,uSeed} L R σ η α (fun n => b n + ε * rateEnvelope h n) ∧
      ∀ n, n₀ ≤ n → b n + ε * rateEnvelope h n ≤ (B + ε) * rateEnvelope h n := by
  have hr (n : ℕ+) : 0 < rateEnvelope h n := by
    have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
    exact div_pos (hh n) (Real.sqrt_pos.mpr hn)
  refine ⟨⟨fun n => add_pos_of_nonneg_of_pos (hb n) (mul_pos hε (hr n)), ?_⟩, ?_⟩
  · exact uniformCoverage_mono hc (fun n => le_add_of_nonneg_right (mul_pos hε (hr n)).le)
  · intro n hn
    rw [add_mul]
    exact add_le_add (henv n hn) le_rfl

/-- The manuscript's finite real constant can always be made strictly positive. -/
theorem positive_capped_constant {L R σ α C : ℝ} {η : Schedule} {h : RateProfile}
    (hh : ∀ n, 0 < h n)
    (hc : UniformCoverage.{uE,uΩ,uSeed} L R σ η α (fun n => C * cappedRate h n)) :
    0 < max C 1 ∧
      ValidBoundary.{uE,uΩ,uSeed} L R σ η α (fun n => max C 1 * cappedRate h n) := by
  have hC : 0 < max C 1 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr (n : ℕ+) : 0 < cappedRate h n := by
    have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
    exact lt_min (by norm_num) (div_pos (hh n) (Real.sqrt_pos.mpr hn))
  exact ⟨hC, fun n => mul_pos hC (hr n),
    uniformCoverage_mono hc (fun n => mul_le_mul_of_nonneg_right (le_max_left _ _) (hr n).le)⟩

/-- Nonnegative terminal weights with a positive final weight have positive finite tails. -/
theorem terminal_tail_positive {T t : ℕ} {b : ℕ → ℝ}
    (ht : t ≤ T) (hb : ∀ i ∈ Finset.Icc t T, 0 ≤ b i) (hT : 0 < b T) :
    0 < ∑ i ∈ Finset.Icc t T, b i :=
  lt_of_lt_of_le hT (Finset.single_le_sum hb (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩))

end TimeUniformSGD
