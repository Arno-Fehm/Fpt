import Fpt.References.MilneConstant.TateGraphRecovery

/-! Extracting a mixed homomorphism after recovering its graph on a power. -/
namespace Fpt.MilneConstant.TateGraph
noncomputable section
variable {K E J Z : Type*} [Field K]
variable [AddCommGroup E] [AddCommGroup J] [AddCommGroup Z] [Module K E] [Module K J] [Module K Z]

/-- Suppose an algebraic operator on a power has image mapping onto the graph
of a proposed homomorphism. A single inner inverse inside the endomorphism
algebra on that same power suffices to realize the mixed map. -/
theorem recover_from_graph_on_power (S : Subring (Module.End K Z)) [IsSemisimpleRing S]
    (i : E →ₗ[K] Z) (hi : Function.Injective i) (p : Z →ₗ[K] E) (q : Z →ₗ[K] J)
    (hp : i.comp p ∈ S) (u : E →ₗ[K] J) (g : S)
    (graph : ∀ z, q (g.val z) = u (p (g.val z)))
    (onto : Function.Surjective (p.comp g.val)) :
    ∃ b : S, u = q.comp (b.val.comp i) := by
  let a := (⟨i.comp p, hp⟩ : S) * g
  obtain ⟨h,hh⟩ := inner_inverse a
  refine ⟨g*h, LinearMap.ext fun x => ?_⟩
  obtain ⟨w, hw⟩ := onto x
  have hw' : a.val w = i x := congrArg i hw
  have id := congrArg (fun s : S => s.val w) hh
  change a.val (h.val (a.val w)) = a.val w at id
  rw [hw'] at id
  have back : p (g.val (h.val (i x))) = x := hi id
  change u x = q (g.val (h.val (i x)))
  exact (congrArg u back).symm.trans (graph _).symm

end
end Fpt.MilneConstant.TateGraph
