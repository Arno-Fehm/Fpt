import WeilConjectures.AlgebraicGeometry.Modules.Ext
import WeilConjectures.AlgebraicGeometry.Modules.PullbackSections

/-! Compatibility of the section corresponding to a unit morphism with pullback. -/

namespace Fpt.MilneConstant

open CategoryTheory AlgebraicGeometry MonoidalCategory Scheme.Modules
open scoped AlgebraicGeometry.Scheme.Modules

universe u
noncomputable section

variable {X Y : Scheme.{u}}

/-- The unit of the ring of global functions pulls back to the unit under
the canonical comparison with the pulled-back structure sheaf. -/
theorem pullbackΓ_unit_one (f : X ⟶ Y) :
    (pullbackObjUnitIso f).inv.app ⊤ (1 : Γ(X, ⊤)) =
      pullbackΓ f (𝟙_ Y.Modules) (1 : Γ(Y, ⊤)) := by
  have h : (pullbackObjUnitIso f).hom.app ⊤
        (pullbackΓ f (𝟙_ Y.Modules) (1 : Γ(Y, ⊤))) = (1 : Γ(X, ⊤)) := by
    exact (congrArg ((pullbackObjUnitIso f).hom.app ⊤)
      (pullbackΓ_apply f (𝟙_ Y.Modules) (1 : Γ(Y, ⊤)))).trans
      ((pullbackObjUnitIso_hom_app_pullbackSection f (1 : Γ(Y, ⊤))).trans
        (map_one (f.app ⊤).hom))
  exact (congrArg ((pullbackObjUnitIso f).inv.app ⊤) h.symm).trans
    (iso_hom_app_inv_app (pullbackObjUnitIso f).symm ⊤ _)

/-- The bijection between sections and unit morphisms intertwines the
canonical pullback of a unit morphism with pullback of its section. -/
theorem unitHomAddEquiv_pullback (f : X ⟶ Y) (L : Y.Modules) (a : 𝟙_ Y.Modules ⟶ L) :
    unitHomAddEquiv ((Scheme.Modules.pullback f).obj L)
      ((pullbackObjUnitIso f).inv ≫ (Scheme.Modules.pullback f).map a) =
        pullbackΓ f L (unitHomAddEquiv L a) := by
  rw [unitHomAddEquiv_comp]
  change ((Scheme.Modules.pullback f).map a).app ⊤
      ((pullbackObjUnitIso f).inv.app ⊤ (1 : Γ(X, ⊤))) =
    pullbackΓ f L (a.app ⊤ (1 : Γ(Y, ⊤)))
  exact (congrArg (((Scheme.Modules.pullback f).map a).app ⊤) (pullbackΓ_unit_one f)).trans
    (pullbackΓ_naturality f a (1 : Γ(Y, ⊤)))

end
end Fpt.MilneConstant
