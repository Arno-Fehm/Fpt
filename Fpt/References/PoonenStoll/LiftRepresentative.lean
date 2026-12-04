import Fpt.References.PoonenStoll.BrauerExact

/-! A class lifting a prescribed H² class has a cocycle representative
lifting any prescribed representative of that class. -/
namespace Fpt.PoonenStoll.Connecting
open QuotientAddGroup
noncomputable section
variable {G A B : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
  [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
  [DistribMulAction G A] [ContinuousSMul G A] [DistribMulAction G B] [ContinuousSMul G B]

theorem exists_representative_lifting (p : A →+ B) (onto : Function.Surjective p)
    (acts : ∀ (g : G) x, p (g • x) = g • p x)
    (x : hTwo G A) (z : twoCocycles G B)
    (hx : mapHTwo (ContinuousMonoidHom.id G) p continuous_of_discreteTopology acts x =
      mk' (differential : C(G,B) →+ _).range z) :
    ∃ u : twoCocycles G A, mk' (differential : C(G,A) →+ _).range u = x ∧
      ∀ t, p (u.val t) = z.val t := by
  obtain ⟨u,rfl⟩ := mk'_surjective (differential : C(G,A) →+ _).range x
  let pc := mapTwoCocycles (ContinuousMonoidHom.id G) p continuous_of_discreteTopology acts
  change mk' (differential : C(G,B) →+ _).range (pc u) = mk' _ z at hx
  have zero : mk' (differential : C(G,B) →+ _).range (pc u-z) = 0 := by rw [map_sub,hx,sub_self]
  obtain ⟨v,hv⟩ := (eq_zero_iff _).mp zero
  let c : C(G,A) := ⟨fun g => (onto (v g)).choose,
    (continuous_of_discreteTopology (f:=fun y => (onto y).choose)).comp v.continuous⟩
  have hc (g : G) : p (c g) = v g := (onto (v g)).choose_spec
  refine ⟨u-differential c,?_,?_⟩
  · have boundary : mk' (differential : C(G,A) →+ _).range (differential c) = 0 :=
      (eq_zero_iff _).mpr ⟨c,rfl⟩
    rw [map_sub,boundary,sub_zero]
  · rintro ⟨g,h⟩
    have eq := congrArg (fun w : twoCocycles G B => w.val (g,h)) hv
    change v g + g • v h - v (g*h) = p (u.val (g,h)) - z.val (g,h) at eq
    change p (u.val (g,h) - (c g + g • c h - c (g*h))) = z.val (g,h)
    rw [map_sub,map_sub,map_add,acts,hc,hc,hc,eq]
    abel

end
end Fpt.PoonenStoll.Connecting
