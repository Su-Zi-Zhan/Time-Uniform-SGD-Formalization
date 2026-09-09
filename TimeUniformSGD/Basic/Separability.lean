import TimeUniformSGD.Basic.Hilbert
import Mathlib.Topology.Algebra.Module.Basic

namespace TimeUniformSGD

set_option autoImplicit false

/-- Separability of the actual countable l2 representative, derived from its finite sums. -/
theorem l2_secondCountable : SecondCountableTopology (lp (fun _ : ℕ => ℝ) 2) := by
  classical
  let e : ℕ → lp (fun _ : ℕ => ℝ) 2 := fun i => lp.single 2 i 1
  let S := Submodule.span ℝ (Set.range e)
  have hd (x : lp (fun _ : ℕ => ℝ) 2) : x ∈ closure (S : Set _) := by
    apply isClosed_closure.mem_of_tendsto (lp.hasSum_single (by norm_num) x)
    apply Filter.Eventually.of_forall
    intro s
    apply subset_closure
    apply Submodule.sum_mem
    intro i _
    have he : e i ∈ S := Submodule.subset_span ⟨i, rfl⟩
    have hs := S.smul_mem (x i) he
    simpa only [e, ← lp.single_smul, smul_eq_mul, mul_one] using hs
  have hsep := ((Set.countable_range e).isSeparable.span (R := ℝ)).closure
  haveI : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℝ) 2) :=
    TopologicalSpace.isSeparable_univ_iff.mp (hsep.mono (fun x _ => hd x))
  infer_instance

/-- No new instance-class field: this follows from the manuscript's allowed ambient spaces. -/
theorem ambient_secondCountable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hE : AmbientAllowed E) : SecondCountableTopology E := by
  rcases hE with hf | hi
  · obtain ⟨d, ⟨e⟩⟩ := hf
    exact e.toHomeomorph.secondCountableTopology
  · obtain ⟨e⟩ := hi
    letI := l2_secondCountable
    exact e.toHomeomorph.secondCountableTopology

end TimeUniformSGD
