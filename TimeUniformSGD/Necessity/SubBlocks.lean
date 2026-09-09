import TimeUniformSGD.Basic.StepSums
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace TimeUniformSGD
set_option autoImplicit false

/-- The first-passage cuts, followed by an unfinished remainder. -/
structure GreedyMassPartition (η : Schedule) (τ : ℝ) (a z : ℕ) where
  count : ℕ
  cut : ℕ → ℕ
  first : cut 0 = a
  bounds : ∀ k, k ≤ count → a ≤ cut k ∧ cut k ≤ z
  strict : ∀ k, k < count → cut k < cut (k+1)
  lower : ∀ k, k < count → τ ≤ ∑ t ∈ Finset.Ico (cut k) (cut (k+1)), η t
  upper : ∀ k, k < count → (∑ t ∈ Finset.Ico (cut k) (cut (k+1)), η t) ≤ 5*τ/4
  minimal : ∀ k, k < count → ∀ s, cut k ≤ s → s < cut (k+1) →
    (∑ t ∈ Finset.Ico (cut k) s, η t) < τ
  remainder : (∑ t ∈ Finset.Ico (cut count) z, η t) < τ

theorem greedyMassPartition_exists (η : Schedule) (τ : ℝ) (hτ : 0 < τ)
    (a z : ℕ) (haz : a ≤ z)
    (hmax : ∀ t ∈ Finset.Ico a z, η t ≤ τ/4) :
    Nonempty (GreedyMassPartition η τ a z) := by
  suffices hs : ∀ d a : ℕ, (∀ t ∈ Finset.Ico a (a+d), η t ≤ τ/4) →
      Nonempty (GreedyMassPartition η τ a (a+d)) by
    simpa only [Nat.add_sub_of_le haz] using hs (z-a) a (by simpa only [Nat.add_sub_of_le haz] using hmax)
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a hmax
    by_cases hrem : (∑ t ∈ Finset.Ico a (a+d), η t) < τ
    · exact ⟨{
        count := 0
        cut := fun _ => a
        first := rfl
        bounds := by intros; exact ⟨le_rfl,Nat.le_add_right _ _⟩
        strict := by intros; omega
        lower := by intros; omega
        upper := by intros; omega
        minimal := by intros; omega
        remainder := hrem }⟩
    · have hex : ∃ r : ℕ, τ ≤ ∑ t ∈ Finset.Ico a (a+r), η t := ⟨d,le_of_not_gt hrem⟩
      let r := Nat.find hex
      have hr : τ ≤ ∑ t ∈ Finset.Ico a (a+r), η t := Nat.find_spec hex
      have hrd : r ≤ d := Nat.find_min' hex (le_of_not_gt hrem)
      have hrpos : 0 < r := by
        by_contra h
        have heq : r = 0 := by omega
        simp only [heq,Nat.add_zero,Finset.Ico_self,Finset.sum_empty] at hr
        linarith
      have hmin : ∀ s < r, (∑ t ∈ Finset.Ico a (a+s), η t) < τ := by
        intro s hs
        exact lt_of_not_ge (Nat.find_min hex hs)
      have hupper : (∑ t ∈ Finset.Ico a (a+r), η t) ≤ 5*τ/4 := by
        have hlast := hmax (a+(r-1)) (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
        have hbefore := hmin (r-1) (by omega)
        have heq : a+r = (a+(r-1))+1 := by omega
        rw [heq,Finset.sum_Ico_succ_top (by omega)]
        linarith
      obtain ⟨p⟩ := ih (d-r) (by omega) (a+r) (by
        intro t ht
        apply hmax t
        simp only [Finset.mem_Ico] at ht ⊢
        omega)
      have hend : a+r+(d-r) = a+d := by omega
      refine ⟨{
        count := p.count+1
        cut := fun k => if k = 0 then a else p.cut (k-1)
        first := by simp
        bounds := ?_
        strict := ?_
        lower := ?_
        upper := ?_
        minimal := ?_
        remainder := ?_ }⟩
      · intro k hk
        cases k with
        | zero => simp
        | succ k =>
          simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_one_sub_one]
          have hb := p.bounds k (by omega)
          omega
      · intro k hk
        cases k with
        | zero => simpa [p.first] using (show a < a+r by omega)
        | succ k => simpa using p.strict k (by omega)
      · intro k hk
        cases k with
        | zero => simpa [p.first] using hr
        | succ k => simpa using p.lower k (by omega)
      · intro k hk
        cases k with
        | zero => simpa [p.first] using hupper
        | succ k => simpa using p.upper k (by omega)
      · intro k hk s hs hs'
        cases k with
        | zero =>
          simp only [↓reduceIte,Nat.reduceAdd,Nat.one_ne_zero,Nat.sub_self,p.first] at hs hs' ⊢
          have hm := hmin (s-a) (by omega)
          simpa only [Nat.add_sub_of_le hs] using hm
        | succ k =>
          simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_one_sub_one] at hs hs' ⊢
          exact p.minimal k (by omega) s hs hs'
      · simpa [hend] using p.remainder

namespace GreedyMassPartition

theorem cut_mono {η : Schedule} {τ : ℝ} {a z : ℕ} (p : GreedyMassPartition η τ a z)
    {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ p.count) : p.cut k ≤ p.cut l := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l hkl ih => exact (ih (by omega)).trans (p.strict l (by omega)).le

theorem sum_blocks {η : Schedule} {τ : ℝ} {a z : ℕ} (p : GreedyMassPartition η τ a z)
    (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range p.count, ∑ t ∈ Finset.Ico (p.cut k) (p.cut (k+1)), f t) =
      ∑ t ∈ Finset.Ico a (p.cut p.count), f t := by
  suffices hs : ∀ K ≤ p.count,
      (∑ k ∈ Finset.range K, ∑ t ∈ Finset.Ico (p.cut k) (p.cut (k+1)), f t) =
        ∑ t ∈ Finset.Ico a (p.cut K), f t by exact hs _ le_rfl
  intro K
  induction K with
  | zero => simp [p.first]
  | succ K ih =>
    intro hK
    rw [Finset.sum_range_succ,ih (by omega)]
    exact Finset.sum_Ico_consecutive f (p.bounds K (by omega)).1 (p.strict K (by omega)).le

theorem mass_lt {η : Schedule} {τ : ℝ} {a z : ℕ} (p : GreedyMassPartition η τ a z) :
    (∑ t ∈ Finset.Ico a z, η t) < (p.count:ℝ)*(5*τ/4)+τ := by
  have hu : (∑ k ∈ Finset.range p.count, ∑ t ∈ Finset.Ico (p.cut k) (p.cut (k+1)), η t) ≤
      (p.count:ℝ)*(5*τ/4) := by
    calc _ ≤ ∑ _k ∈ Finset.range p.count, 5*τ/4 :=
          Finset.sum_le_sum (fun k hk => p.upper k (Finset.mem_range.mp hk))
         _ = _ := by simp
  rw [p.sum_blocks η] at hu
  have heq := Finset.sum_Ico_consecutive η (p.bounds p.count le_rfl).1 (p.bounds p.count le_rfl).2
  linarith [p.remainder]

theorem count_lower {η : Schedule} {τ : ℝ} {a z : ℕ}
    (p : GreedyMassPartition η τ a z) (hτ : 0 < τ) :
    (4/5:ℝ)*(∑ t ∈ Finset.Ico a z, η t)/τ-4/5 ≤ (p.count:ℝ) := by
  have hm := p.mass_lt
  have hd := (div_lt_iff₀ hτ).mpr (show (4/5:ℝ)*(∑ t ∈ Finset.Ico a z, η t) <
      ((p.count:ℝ)+4/5)*τ by nlinarith)
  linarith

theorem count_lower_of_mass {η : Schedule} {τ : ℝ} {a z : ℕ}
    (p : GreedyMassPartition η τ a z) (hτ : 0 < τ)
    (hH : 2*τ ≤ ∑ t ∈ Finset.Ico a z, η t) :
    2*(∑ t ∈ Finset.Ico a z, η t)/(5*τ) ≤ (p.count:ℝ) := by
  apply (div_le_iff₀ (by positivity : 0 < 5*τ)).mpr
  have hm := p.mass_lt
  nlinarith

theorem length_sum_le {η : Schedule} {τ : ℝ} {a z : ℕ}
    (p : GreedyMassPartition η τ a z) :
    (∑ k ∈ Finset.range p.count, ((p.cut (k+1)-p.cut k : ℕ):ℝ)) ≤ ((z-a:ℕ):ℝ) := by
  have heq := p.sum_blocks (fun _ => (1:ℝ))
  simp only [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one] at heq
  rw [heq]
  exact_mod_cast Nat.sub_le_sub_right (p.bounds p.count le_rfl).2 a

end GreedyMassPartition

def SubBlockAlgebraStatement : Prop :=
  ∀ (η : Schedule), NonnegativeSchedule η → ∀ τ : ℝ, 0 < τ → ∀ j : ℕ,
    (∀ t ∈ Finset.Ico (dyadicTime j) (dyadicTime (j+1)), η t ≤ τ/4) →
    ∃ p : GreedyMassPartition η τ (dyadicTime j) (dyadicTime (j+1)),
      (4/5:ℝ)*epochMass η j/τ-4/5 ≤ (p.count:ℝ) ∧
      (2*τ ≤ epochMass η j → 2*epochMass η j/(5*τ) ≤ (p.count:ℝ)) ∧
      (∑ k ∈ Finset.range p.count, ((p.cut (k+1)-p.cut k:ℕ):ℝ)) ≤ (dyadicTime j:ℝ)

theorem subBlockAlgebra_proved : SubBlockAlgebraStatement := by
  intro η _ τ hτ j hmax
  obtain ⟨p⟩ := greedyMassPartition_exists η τ hτ _ _ (dyadicTime_mono (Nat.le_succ j)) hmax
  refine ⟨p,p.count_lower hτ,p.count_lower_of_mass hτ,?_⟩
  simpa only [dyadicTime_succ,two_mul,Nat.add_sub_cancel_left] using p.length_sum_le

end TimeUniformSGD
