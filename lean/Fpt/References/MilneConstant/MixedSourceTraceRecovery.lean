import Fpt.References.MilneConstant.EndomorphismTraceCriterion
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Recovering graphs by testing morphisms out of the elliptic factor. -/
namespace Fpt.MilneConstant.TateGraph
noncomputable section
variable {K E Z J H : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup Z] [Module K Z] [AddCommGroup J] [Module K J]
  [AddCommGroup H] [Module K H]

/-- In a finite-dimensional algebra, a subspace with zero left
annihilator for the trace pairing already spans the algebra. -/
theorem surjective_of_trace_tests {A V : Type*} [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [Module.Finite K A]
    (ρ : A →ₐ[K] Module.End K V) (t : H →ₗ[K] A)
    (detect : ∀ a : A, (∀ h, LinearMap.trace K V (ρ (a * t h)) = 0) → a = 0) :
    Function.Surjective t := by
  let I := LinearMap.range t
  let pairing := (actionTraceForm ρ).compl₂ I.subtype
  have inj : Function.Injective pairing := (injective_iff_map_eq_zero _).2 (by
    intro a ha
    apply detect a
    intro h
    exact congrArg (fun φ : Module.Dual K I => φ ⟨t h,h,rfl⟩) ha)
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  rw [Subspace.dual_finrank_eq] at bound
  apply LinearMap.range_eq_top.mp
  exact Submodule.eq_top_of_finrank_eq (le_antisymm I.finrank_le bound)

/-- Suppose the algebraic maps from Z to the elliptic source are detected by
their traces against algebraic maps in the reverse direction. Then graph
recovery only needs the algebra on the source, not semisimplicity on Z. -/
theorem recover_from_graph_by_source_traces [Module.Finite K E]
    (C : Subalgebra K (Module.End K E)) (h : H →ₗ[K] (E →ₗ[K] Z))
    (f : Z →ₗ[K] E) (q : Z →ₗ[K] J) (u : E →ₗ[K] J)
    (onto : Function.Surjective f) (graph : ∀ z, q z = u (f z))
    (hf : ∀ x, f.comp (h x) ∈ C)
    (detect : ∀ a : C,
      (∀ x, LinearMap.trace K E (a.val.comp (f.comp (h x))) = 0) → a.val.comp f = 0) :
    ∃ x : H, f.comp (h x) = LinearMap.id ∧ u = q.comp (h x) := by
  let t : H →ₗ[K] C := ((LinearMap.llcomp K E Z E f).comp h).codRestrict C.toSubmodule hf
  have surj : Function.Surjective t := by
    apply surjective_of_trace_tests C.val t
    intro a ha
    have eq := detect a ha
    apply Subtype.ext
    ext y
    obtain ⟨z,rfl⟩ := onto y
    exact LinearMap.congr_fun eq z
  obtain ⟨x,hx⟩ := surj 1
  have inv : f.comp (h x) = LinearMap.id := congrArg Subtype.val hx
  refine ⟨x,inv,LinearMap.ext fun e => ?_⟩
  change u e = q (h x e)
  rw [graph, show f (h x e) = e from LinearMap.congr_fun inv e]

end
end Fpt.MilneConstant.TateGraph
