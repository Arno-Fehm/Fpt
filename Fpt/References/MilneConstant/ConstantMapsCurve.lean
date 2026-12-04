import Fpt.References.MilneConstant.ConstantMaps
import WeilConjectures.AlgebraicGeometry.Curve.CoherentSheaf

/-! Extension of generic sections over a smooth integral curve. -/
namespace Fpt.MilneConstant.ConstantMaps
noncomputable section
open CategoryTheory AlgebraicGeometry MonObj
universe u

/-- The valuative hypothesis of the extension theorem holds at every point of the smooth curve. -/
def smoothRestrictionEquiv {k : Type u} [Field k] (C A : Over (Spec (.of k)))
    [IsIntegral C.left] [SmoothOfRelativeDimension 1 C.hom] [GrpObj A] [IsProper A.hom] :
    Additive (C ⟶ A) ≃+ Additive (generic C ⟶ A) := by
  have : Smooth C.hom := SmoothOfRelativeDimension.smooth 1 C.hom
  have : IsRegular C.left := IsRegular.of_smooth C.hom
  exact restrictionEquiv A (Scheme.valuationRing_stalk_of_smoothOfRelativeDimension_one C.hom)

/-- A generic section of any proper scheme over a smooth integral curve extends uniquely.
In particular, a generically trivial proper torsor on the curve already has a section. -/
theorem existsUnique_section_of_generic {k : Type u} [Field k] {C : Scheme.{u}}
    (π : C ⟶ Spec (.of k)) [IsIntegral C] [SmoothOfRelativeDimension 1 π] [C.IsSeparated]
    {T : Scheme.{u}} (p : T ⟶ C) [IsProper p] (g : Spec C.functionField ⟶ T)
    (hg : g ≫ p = C.fromSpecFunctionField) :
    ∃! s : C ⟶ T, s ≫ p = 𝟙 C ∧ C.fromSpecFunctionField ≫ s = g := by
  let X : Over C := Over.mk (𝟙 C)
  let Y : Over C := Over.mk p
  have : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  have : IsRegular C := IsRegular.of_smooth π
  have : IsIntegral X.left := (inferInstance : IsIntegral C)
  have : IsProper Y.hom := (inferInstance : IsProper p)
  let G : generic X ⟶ Y := Over.homMk g (by
    change g ≫ p = C.fromSpecFunctionField ≫ 𝟙 C
    simpa using hg)
  obtain ⟨s, hs⟩ := genericPoint_surjective Y
    (X := X) (Scheme.valuationRing_stalk_of_smoothOfRelativeDimension_one π) G
  refine ⟨s.left, ⟨s.w, congrArg CommaMorphism.left hs⟩, ?_⟩
  rintro t ⟨ht, ht'⟩
  apply ext_of_isDominant_of_isSeparated p (ht.trans s.w.symm) C.fromSpecFunctionField
  exact ht'.trans (congrArg CommaMorphism.left hs).symm

end
end Fpt.MilneConstant.ConstantMaps
