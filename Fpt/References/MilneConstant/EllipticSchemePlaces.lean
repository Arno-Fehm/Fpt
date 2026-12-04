import Fpt.References.MilneConstant.ShaWeilRationalPointCentre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic

/-! A morphism of curves pulls functions regular at the image back to functions
regular at the source. On the elliptic projective model these are the
valuation rings of TauCeti's named places. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u
variable {k L S : Type u} [Field k] [Field L] [Field S] [Algebra k L] [Algebra k S]

private theorem stalk_functionFieldMap {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] (x : X) (a : Y.presheaf.stalk (f x)) :
    f.functionFieldMap (algebraMap (Y.presheaf.stalk (f x)) Y.functionField a) =
      algebraMap (X.presheaf.stalk x) X.functionField (f.stalkMap x a) := by
  obtain ⟨U,hu,s,rfl⟩ := TopCat.Presheaf.exists_germ_eq Y.presheaf a
  have : Nonempty U := ⟨⟨f x,hu⟩⟩
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨x,hu⟩⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField, f.germ_stalkMap_apply]
  exact (congr($(f.germToFunctionField_functionFieldMap U) s)).trans
    (X.algebraMap_germ_eq_germToFunctionField (show x ∈ f ⁻¹ᵁ U from hu) (f.app U s)).symm

theorem modelPlace_pullback_regular (X : AlgebraicCurve.CurveModel k L)
    (Y : AlgebraicCurve.CurveModel k S) (f : X.C ⟶ Y.C) [IsDominant f]
    (x : closedPoints X.C) (y : closedPoints Y.C) (image : f x.val = y.val)
    (j : S →+* L)
    (comp : ∀ t, j (Y.ffEquiv.symm t) = X.ffEquiv.symm (f.functionFieldMap t)) :
    ∀ a ∈ (modelPlaceEquiv Y y).integers, j a ∈ (modelPlaceEquiv X x).integers := by
  intro a ha
  rw [modelPlaceEquiv_integers] at ha ⊢
  change a ∈ (Y.placeOfPoint y).toValuationSubring.toSubring at ha
  change j a ∈ (X.placeOfPoint x).toValuationSubring.toSubring
  rw [← Y.range_stalk_eq] at ha
  rw [← X.range_stalk_eq]
  obtain ⟨v,rfl⟩ := ha
  cases y with
  | mk y hy =>
    change f x.val = y at image
    subst y
    refine ⟨f.stalkMap x.val v,?_⟩
    change X.ffEquiv.symm _ = j (Y.ffEquiv.symm _)
    rw [comp,stalk_functionFieldMap]

end
end Fpt.MilneConstant.ShaTate
