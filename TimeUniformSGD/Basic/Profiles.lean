import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.PNat.Basic

namespace TimeUniformSGD

set_option autoImplicit false

abbrev RateProfile := ℕ+ → ℝ
abbrev Schedule := ℕ → ℝ

def NonnegativeSchedule (η : Schedule) : Prop := ∀ t, 0 ≤ η t

def AdmissibleProfile (h : RateProfile) : Prop :=
  (∀ n, 0 < h n) ∧
  (∃ n₀ : ℕ+, ∀ m n : ℕ+, n₀ ≤ m → m ≤ n → h m ≤ h n) ∧
  Asymptotics.IsLittleO Filter.atTop h (fun n : ℕ+ => Real.sqrt (n : ℝ))

/-- Natural index j represents the paper's positive dyadic index j+1. -/
def dyadicIndex (j : ℕ) : ℕ+ := ⟨2 ^ (j + 1), pow_pos (by decide) _⟩

def DyadicSummable (h : RateProfile) : Prop :=
  Summable (fun j : ℕ => 1 / (h (dyadicIndex j)) ^ 2)

noncomputable def rateEnvelope (h : RateProfile) (n : ℕ+) : ℝ :=
  h n / Real.sqrt (n : ℝ)

noncomputable def cappedRate (h : RateProfile) (n : ℕ+) : ℝ :=
  min 1 (rateEnvelope h n)

def stepMass (η : Schedule) (n : ℕ) : ℝ := ∑ t ∈ Finset.range n, η t

def stepEnergy (η : Schedule) (n : ℕ) : ℝ := ∑ t ∈ Finset.range n, (η t) ^ 2

def dyadicTime (j : ℕ) : ℕ := 2 ^ j

/-- Unlike `dyadicIndex`, this uses the paper's actual epoch index j (including 0). -/
noncomputable def epochProfile (h : RateProfile) (j : ℕ) : ℝ :=
  h ⟨dyadicTime j, pow_pos (by decide) j⟩

def epochMass (η : Schedule) (j : ℕ) : ℝ :=
  ∑ t ∈ Finset.Ico (dyadicTime j) (dyadicTime (j + 1)), η t

noncomputable def normalizedMass (η : Schedule) (j : ℕ) : ℝ :=
  stepMass η (dyadicTime j) / Real.sqrt (dyadicTime j : ℝ)

def dyadicEnergy (η : Schedule) (j : ℕ) : ℝ := stepEnergy η (dyadicTime j)

/-- Source lemma `lem:summability-epoch`; proved in `Sufficiency/EpochBounds`. -/
def SummabilityEpochStatement : Prop :=
  ∀ a : ℕ → ℝ,
    (∀ j, 0 < a j) →
    (∃ j₀, ∀ i j, j₀ ≤ i → i ≤ j → a i ≤ a j) →
    Summable (fun j : ℕ => 1 / (a (j + 1)) ^ 2) →
    Filter.Tendsto (fun j : ℕ => (j : ℝ) / (a j) ^ 2) Filter.atTop (nhds 0)

end TimeUniformSGD
