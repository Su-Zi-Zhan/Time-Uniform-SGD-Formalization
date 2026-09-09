import TimeUniformSGD.Necessity.FlatObjective
import TimeUniformSGD.Basic.StepSums

namespace TimeUniformSGD

set_option autoImplicit false

noncomputable def flatIterate (η ζ : ℕ → ℝ) (lam a initial : ℝ) : ℕ → ℝ
  | 0 => initial
  | t + 1 => flatIterate η ζ lam a initial t -
      η t * (deriv (flatObjective lam a) (flatIterate η ζ lam a initial t) + ζ t)

noncomputable def quadraticIterate (η ζ : ℕ → ℝ) (lam initial : ℝ) : ℕ → ℝ
  | 0 => initial
  | t + 1 => quadraticIterate η ζ lam initial t -
      η t * (lam * quadraticIterate η ζ lam initial t + ζ t)

/-- Pathwise bound and limit of lem:appendix-quartic-to-quadratic.
Pointwise bounds for all t≤n are equivalent to its finite-maximum bound. -/
def FlatTransferStatement : Prop :=
  ∀ L lam : ℝ, 0 < L → 0 < lam → lam ≤ L →
    ∀ (η ζ : ℕ → ℝ) (initial : ℝ) (n : ℕ+), NonnegativeSchedule η →
      lam * stepMass η n ≤ 1 / 2 →
      (∀ a : ℝ, 0 < a → (∀ t : ℕ, t ≤ (n : ℕ) →
        |flatIterate η ζ lam a initial t - quadraticIterate η ζ lam initial t| ≤
          lam * a * stepMass η n) ∧ lam * a * stepMass η n ≤ a / 2) ∧
      Filter.Tendsto
        (fun a : ℝ => flatObjective lam a (flatIterate η ζ lam a initial n))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (quadraticObjective lam (quadraticIterate η ζ lam initial n)))

theorem flat_transfer_distance {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a)
    (η ζ : ℕ → ℝ) (initial : ℝ) (n : ℕ) (hη : NonnegativeSchedule η)
    (hsmall : lam * stepMass η n ≤ 1 / 2) :
    ∀ t : ℕ, t ≤ n → |flatIterate η ζ lam a initial t - quadraticIterate η ζ lam initial t| ≤
      lam * a * stepMass η t := by
  have hstep (t : ℕ) (ht : t < n) : lam * η t ≤ 1 / 2 := by
    have he : η t ≤ stepMass η n := Finset.single_le_sum (fun k hk => hη k) (Finset.mem_range.mpr ht)
    exact (mul_le_mul_of_nonneg_left he hlam.le).trans hsmall
  intro t
  induction t with
  | zero => intro ht; simp [flatIterate, quadraticIterate]
  | succ t ih =>
    intro ht
    have hit := ih (by omega)
    have hcoef : 0 ≤ 1 - lam * η t := by have := hstep t (by omega); linarith
    have hcoef1 : 1 - lam * η t ≤ 1 := by have := mul_nonneg hlam.le (hη t); linarith
    let D := flatIterate η ζ lam a initial t - quadraticIterate η ζ lam initial t
    let e := deriv (flatObjective lam a) (flatIterate η ζ lam a initial t) -
      lam * flatIterate η ζ lam a initial t
    have he : |e| ≤ lam * a := flat_derivative_error hlam ha _
    have hrec : flatIterate η ζ lam a initial (t + 1) - quadraticIterate η ζ lam initial (t + 1) =
        (1 - lam * η t) * D - η t * e := by
      simp only [flatIterate, quadraticIterate, D, e]
      ring
    rw [hrec, stepMass_succ]
    calc
      _ ≤ |(1 - lam * η t) * D| + |η t * e| := abs_sub _ _
      _ = (1 - lam * η t) * |D| + η t * |e| := by rw [abs_mul, abs_mul,
        abs_of_nonneg hcoef, abs_of_nonneg (hη t)]
      _ ≤ |D| + η t * (lam * a) := add_le_add
        (by nlinarith [abs_nonneg D]) (mul_le_mul_of_nonneg_left he (hη t))
      _ ≤ lam * a * stepMass η t + η t * (lam * a) := by dsimp only [D]; linarith only [hit]
      _ = _ := by ring

theorem flatTransfer_proved : FlatTransferStatement := by
  intro L lam hL hlam hlamL η ζ initial n hη hsmall
  have hmass (t : ℕ) (ht : t ≤ (n : ℕ)) : stepMass η t ≤ stepMass η n := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht) (fun k hk hk' => hη k)
  have hb (a : ℝ) (ha : 0 < a) (t : ℕ) (ht : t ≤ (n : ℕ)) :
      |flatIterate η ζ lam a initial t - quadraticIterate η ζ lam initial t| ≤
        lam * a * stepMass η n :=
    (flat_transfer_distance hlam ha η ζ initial n hη hsmall t ht).trans
      (mul_le_mul_of_nonneg_left (hmass t ht) (mul_pos hlam ha).le)
  refine ⟨fun a ha => ⟨hb a ha, ?_⟩, ?_⟩
  · have hm := mul_le_mul_of_nonneg_left hsmall ha.le
    nlinarith only [hm]
  · have hz : Filter.Tendsto (fun a : ℝ => lam * a * stepMass η n)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : Continuous (fun a : ℝ => lam * a * stepMass η n) := by fun_prop
      simpa only [mul_zero, zero_mul] using hc.continuousAt.tendsto.mono_left
        (show nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0 from nhdsWithin_le_nhds)
    have hd : Filter.Tendsto (fun a : ℝ => flatIterate η ζ lam a initial n - quadraticIterate η ζ lam initial n)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      apply squeeze_zero_norm' _ hz
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact hb a ha n le_rfl
    have hx : Filter.Tendsto (fun a : ℝ => flatIterate η ζ lam a initial n)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (quadraticIterate η ζ lam initial n)) := by
      have ht := hd.add_const (quadraticIterate η ζ lam initial n)
      simpa only [sub_add_cancel, zero_add] using ht
    have ha0 : Filter.Tendsto (fun a : ℝ => a) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by exact continuous_id.continuousAt)
    have hval := (((ha0.pow 2).add (hx.pow 2)).sqrt.sub ha0).pow 2 |>.const_mul (lam / 2)
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_add, sub_zero, Real.sq_sqrt (sq_nonneg _),
      flatObjective, quadraticObjective] using hval

end TimeUniformSGD
