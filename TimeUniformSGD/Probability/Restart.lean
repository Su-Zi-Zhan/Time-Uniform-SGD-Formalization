import TimeUniformSGD.Probability.Coverage
import TimeUniformSGD.Probability.AdaptedProcess
import TimeUniformSGD.Probability.TerminalInequality

namespace TimeUniformSGD

set_option autoImplicit false

universe uE uΩ uSeed

open MeasureTheory ProbabilityTheory

def restartEvent {L R σ : ℝ} (P : ProblemInstance L R σ) (η : Schedule)
    (m : ℕ) (r : ℕ+) (γ δ : ℝ) (y : P.Ω → P.E) : Set P.Ω :=
  {ω | P.objective.f (sgd P η (m + (r : ℕ)) ω) - P.objective.f (y ω) ≤
    4 * sqDistance (y ω) (sgd P η m ω) / (γ * (r : ℝ)) +
      6 * σ ^ 2 * γ * harmonic r + 9 * σ ^ 2 * γ * Real.log (1 / δ)}

/-- Source: thm:additive-conditional-restart. The event indicator is bounded;
no integrability or boundedness restriction is added to the comparator. -/
def RestartStatement : Prop :=
  ∀ L R σ : ℝ, 0 < L → 0 < R → 0 < σ →
    ∀ (P : ProblemInstance.{uE, uΩ, uSeed} L R σ) (η : Schedule),
      NonnegativeSchedule η → ∀ (m : ℕ) (r : ℕ+) (γ : ℝ),
        0 < γ → γ ≤ 1 / (2 * L) →
        (∀ t : ℕ, m ≤ t → t < m + (r : ℕ) → η t = γ) →
        ∀ y : P.Ω → P.E, Measurable[P.F m] y →
          ∀ δ : ℝ, 0 < δ → δ < 1 →
            ∀ᵐ ω ∂P.μ,
              1 - δ ≤ (P.μ[(restartEvent P η m r γ δ y).indicator (fun _ => (1 : ℝ)) | P.F m]) ω

theorem restart_proved : RestartStatement := by
  intro L R σ hL hR hσ P η hη m r γ hγ hsmall hconst y hym δ hδ0 hδ1
  let 𝒢 := blockFiltration P m
  let X : ℕ → P.Ω → P.E := fun i => sgd P η (m + i)
  let Z : ℕ → P.Ω → P.E := fun i => oracleNoise P η (m + i)
  have hXm : ∀ i, StronglyMeasurable[𝒢 i] (X i) := by
    intro i
    exact (sgd_adapted P η (m + i)).stronglyMeasurable
  have hZm : ∀ i, StronglyMeasurable[𝒢 (i + 1)] (Z i) := by
    intro i
    exact (block_noise_interface P hL.le η m i).1.stronglyMeasurable
  have hZn : ∀ i, ConditionalNoise P.μ (𝒢 i) σ (Z i) := by
    intro i
    exact (block_noise_interface P hL.le η m i).2
  have hym' : StronglyMeasurable[𝒢 0] y := by
    change StronglyMeasurable[P.F m] y
    exact hym.stronglyMeasurable
  have hX : ∀ i ∈ Finset.range (r : ℕ), ∀ ω,
      X (i + 1) ω = X i ω - γ • (gradient P.objective.f (X i ω) + Z i ω) := by
    intro i hi ω
    have hiR : i < (r : ℕ) := Finset.mem_range.mp hi
    have heta : η (m + i) = γ := hconst (m + i) (by omega) (by omega)
    change sgd P η (m + (i + 1)) ω =
      sgd P η (m + i) ω - γ •
        (gradient P.objective.f (sgd P η (m + i) ω) + oracleNoise P η (m + i) ω)
    rw [show m + (i + 1) = (m + i) + 1 by omega, sgd, heta]
    unfold oracleNoise
    congr 2
    module
  have ht := terminal_inequality_conditional P.objective hL (T := (r : ℕ)) r.pos
    hσ hγ hsmall X Z y hXm hZm hZn hym' hX hδ0 hδ1
  filter_upwards [ht] with ω hω
  simpa only [𝒢, X, Z, blockFiltration_apply, Nat.add_zero,
    terminalInequalityEvent, restartEvent] using hω

end TimeUniformSGD
