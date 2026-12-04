import Fpt.References.MilneConstant.LocalRestriction

/-! Functoriality of localization through a subgroup when the maps of
separable closures agree on the composite. -/
namespace Fpt.MilneConstant
open Fpt.EllipticGalois Fpt.Kummer
noncomputable section
attribute [local instance] Classical.decEq
variable {K L D : Type} [Field K] [Field L] [Field D]
  {W : WeierstrassCurve K} {V : WeierstrassCurve L} {U : WeierstrassCurve D}

theorem subgroup_localisation_comp (H : Subgroup (Galois K))
    (f : LocalMap W V) (g : LocalMap V U) (h : LocalMap W U)
    (ffix : ∀ s, f.res s ∈ H) (hfix : ∀ s, h.res s ∈ H)
    (hl : ∀ a, g.lift (f.lift a) = h.lift a)
    (x : continuousHOne H (GeometricPoints W)) :
    g.cochains.hOne ((subgroupCochains f H ffix).hOne x) = (subgroupCochains h H hfix).hOne x := by
  have hp (P : GeometricPoints W) : g.points (f.points P) = h.points P :=
    DFunLike.congr_fun ((g.coordinates.comp f.coordinates).congr h.coordinates hl) P
  have hr (s : Galois D) : f.res (g.res s) = h.res s := by
    apply AlgEquiv.ext
    intro a
    apply h.lift.injective
    exact (hl _).symm.trans ((congrArg g.lift (f.intertwines (g.res s) a)).trans
      ((g.intertwines s (f.lift a)).trans ((congrArg (fun z => s z) (hl a)).trans (h.intertwines s a).symm)))
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  apply congrArg (QuotientAddGroup.mk' (geometricCoboundary U).range)
  apply Subtype.ext
  funext s
  let p : H := ⟨f.res (g.res s),ffix _⟩
  let q : H := ⟨h.res s,hfix _⟩
  change g.points (f.points (z.val p)) = h.points (z.val q)
  exact (hp _).trans (congrArg (fun a => h.points (z.val a)) (show p=q from Subtype.ext (hr s)))

end
end Fpt.MilneConstant
