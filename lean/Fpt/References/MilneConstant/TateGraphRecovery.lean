import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Projection

/-! Recovering a homomorphism between two different Tate spaces from its
graph. This is the endomorphism-algebra step of Tate's finite-field proof. -/
namespace Fpt.MilneConstant.TateGraph
noncomputable section

/-- Every element of a semisimple ring admits an inner inverse. The
projection of the regular left module onto the principal left ideal `S a`
computes the inverse needed here. -/
theorem inner_inverse {S : Type*} [Ring S] [IsSemisimpleRing S] (a : S) :
    ∃ b : S, a*b*a=a := by
  let I := LinearMap.range (LinearMap.mulRight S a)
  obtain ⟨J,hJ⟩ := exists_isCompl I
  let p := I.projection J hJ
  have ha : a∈I := ⟨1,one_mul _⟩
  have hp : p a=a := I.projection_apply_of_mem_left hJ ha
  obtain ⟨b,hb⟩ := I.projection_apply_mem hJ 1
  change b*a=p 1 at hb
  refine ⟨b,?_⟩
  calc a*b*a = a*p 1 := by rw [mul_assoc,hb]
       _ = p (a • (1:S)) := (p.map_smul a 1).symm
       _ = a := by simpa only [smul_eq_mul,mul_one] using hp

variable {k J E : Type*} [Field k] [AddCommGroup J] [Module k J] [AddCommGroup E] [Module k E]

/-- Projection onto the source summand of the product. -/
def firstFactor : Module.End k (J×E) := (LinearMap.inl k J E).comp (LinearMap.fst k J E)

/-- Suppose an algebraic endomorphism of the product has image the graph
of `u` on rational Tate modules. Its source-to-target matrix entry after
composition with another algebraic endomorphism is exactly `u`.
The semisimple algebra need not contain all linear endomorphisms. -/
theorem recover_from_graph (S : Subring (Module.End k (J×E))) [IsSemisimpleRing S]
    (hP : firstFactor (k:=k) (J:=J) (E:=E) ∈ S) (u : J →ₗ[k] E) (g : S)
    (image_le : ∀ t, ((g.1) t).2=u (((g.1) t).1))
    (image_ge : ∀ x : J, ∃ t, (g.1) t=(x,u x)) :
    ∃ b : S, u=(LinearMap.snd k J E).comp ((b.val).comp (LinearMap.inl k J E)) := by
  let p : S := ⟨firstFactor,hP⟩
  let a := p*g
  obtain ⟨h,hh⟩ := inner_inverse a
  refine ⟨g*h,LinearMap.ext fun x => ?_⟩
  obtain ⟨y,hy⟩ := image_ge x
  have ha : a.val y=(x,0) := congrArg (firstFactor (k:=k) (J:=J) (E:=E)) hy
  have he := congrArg (fun c : S => c.val y) hh
  change a.val (h.val (a.val y))=a.val y at he
  rw [ha] at he
  have fst : (g.val (h.val (x,0))).1=x := congrArg Prod.fst he
  change u x=(g.val (h.val (x,0))).2
  rw [image_le,fst]

end
end Fpt.MilneConstant.TateGraph
