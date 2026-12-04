import Fpt.References.MilneConstant.LocalRestriction

/-! A localization map for which both the group map and the coefficient
map are isomorphisms induces an isomorphism on continuous H¹. -/
namespace Fpt.MilneConstant
open Fpt.Kummer
noncomputable section
variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [CompactSpace H] [T2Space G]
variable {A B : Type*} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
  [DistribMulAction G A] [ContinuousSMul G A] [DistribMulAction H B] [ContinuousSMul H B]

theorem bijective_localisation (r : H →ₜ* G) (f : A →+ B)
    (acts : ∀ h x, f (r h • x) = h • f x)
    (hr : Function.Bijective r) (hf : Function.Bijective f) :
    Function.Bijective (localisation r f continuous_of_discreteTopology acts).hOne := by
  let e := MulEquiv.ofBijective r.toMonoidHom hr
  let a := AddEquiv.ofBijective f hf
  let s : G →ₜ* H := ⟨e.symm.toMonoidHom,(Continuous.homeoOfEquivCompactToT2 (f:=e.toEquiv) r.continuous).symm.continuous⟩
  have invacts (g : G) (y : B) : a.symm (s g • y) = g • a.symm y := by
    apply a.injective
    calc
      a (a.symm (s g • y)) = s g • y := a.apply_symm_apply _
      _ = s g • f (a.symm y) := congrArg (fun z => s g • z) (a.apply_symm_apply y).symm
      _ = f (r (s g) • a.symm y) := (acts (s g) (a.symm y)).symm
      _ = a (g • a.symm y) := congrArg (fun t => f (t • a.symm y)) (e.apply_symm_apply g)
  let back := (localisation s a.symm.toAddMonoidHom continuous_of_discreteTopology invacts).hOne
  have left : Function.LeftInverse back (localisation r f continuous_of_discreteTopology acts).hOne := by
    intro x
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    apply congrArg (QuotientAddGroup.mk' (coboundary G A).range)
    apply Subtype.ext
    funext g
    exact (a.symm_apply_apply _).trans (congrArg z.val (e.apply_symm_apply g))
  have right : Function.RightInverse back (localisation r f continuous_of_discreteTopology acts).hOne := by
    intro x
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    apply congrArg (QuotientAddGroup.mk' (coboundary H B).range)
    apply Subtype.ext
    funext h
    exact (a.apply_symm_apply _).trans (congrArg z.val (e.symm_apply_apply h))
  exact ⟨left.injective,right.surjective⟩

end
end Fpt.MilneConstant
