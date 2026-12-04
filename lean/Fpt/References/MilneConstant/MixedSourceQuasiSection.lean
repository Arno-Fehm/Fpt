import Fpt.References.MilneConstant.MixedTraceScalarExtension
import Fpt.References.MilneConstant.MixedSourceTraceRecovery

/-! Mixed graph recovery from quasi-sections of rational maps to the source. -/
namespace Fpt.MilneConstant.TateGraph
noncomputable section
variable {k K E Z J H : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]
  [AddCommGroup E] [Module K E] [Module.Finite K E] [Nontrivial E]
  [AddCommGroup Z] [Module K Z] [AddCommGroup J] [Module K J]
  [AddCommGroup H] [Module K H]
  [Module k (Z →ₗ[K] E)] [IsScalarTower k K (Z →ₗ[K] E)]

/-- Every nonzero rational row has a multiple of the identity as a
composition with an actual column. Rationality of the composition traces
then transports detection to dyadic linear combinations of those rows. -/
theorem mixed_graph_of_ground_quasi_sections
    (C : Subalgebra K (Module.End K E)) (h : H →ₗ[K] (E →ₗ[K] Z))
    (U : Submodule k (Z →ₗ[K] E)) {ι : Type*} (cols : ι → H)
    (tr : ι → U →ₗ[k] k)
    (tr_eq : ∀ i (v : U), LinearMap.trace K E (v.val.comp (h (cols i))) = algebraMap k K (tr i v))
    (section_of_ne : ∀ v : U, v ≠ 0 → ∃ (i : ι) (c : K), c ≠ 0 ∧
      v.val.comp (h (cols i)) = c • LinearMap.id)
    (f : Z →ₗ[K] E) (q : Z →ₗ[K] J) (u : E →ₗ[K] J)
    (onto : Function.Surjective f) (graph : ∀ z, q z = u (f z))
    (closed : ∀ a : C, a.val.comp f ∈ Submodule.span K (U : Set (Z →ₗ[K] E)))
    (hf : ∀ x, f.comp (h x) ∈ C) :
    ∃ x : H, f.comp (h x) = LinearMap.id ∧ u = q.comp (h x) := by
  let test (i : ι) := (LinearMap.trace K E).comp
    ((LinearMap.llcomp K E Z E).flip (h (cols i)))
  have sep (v : U) (hv : ∀ i, tr i v = 0) : v = 0 := by
    by_contra hn
    obtain ⟨i,c,hc,hi⟩ := section_of_ne v hn
    have eq := tr_eq i v
    rw [hi, map_smul, LinearMap.trace_id, hv, map_zero, smul_eq_mul] at eq
    exact (mul_ne_zero hc (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')) eq
  apply recover_from_graph_by_source_traces C h f q u onto graph hf
  intro a ha
  exact separating_tests_on_scalar_span U test tr tr_eq sep (closed a) (fun i => ha (cols i))

end
end Fpt.MilneConstant.TateGraph
