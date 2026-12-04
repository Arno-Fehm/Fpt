import WeilConjectures.Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-! Generic points of a proper group over the constant field and sections of proper torsors. -/
namespace Fpt.MilneConstant.ConstantMaps
noncomputable section
open CategoryTheory AlgebraicGeometry MonObj
universe u

variable {S : Scheme.{u}} (X : Over S) [IsIntegral X.left]

/-- The function field of `X`, as a point over the same base. -/
abbrev generic : Over S := Over.mk (X.left.fromSpecFunctionField ≫ X.hom)

def genericPoint : generic X ⟶ X := Over.homMk X.left.fromSpecFunctionField

variable {X}

theorem genericPoint_injective (Y : Over S) [IsSeparated Y.hom] :
    Function.Injective (fun f : X ⟶ Y => genericPoint X ≫ f) := by
  intro f g e
  apply Over.OverMorphism.ext
  apply ext_of_isDominant_of_isSeparated Y.hom (f.w.trans g.w.symm) X.left.fromSpecFunctionField
  exact congrArg CommaMorphism.left e

theorem genericPoint_surjective [S.IsSeparated] (Y : Over S) [IsProper Y.hom]
    (hv : ∀ x : X.left, ValuationRing (X.left.presheaf.stalk x)) :
    Function.Surjective (fun f : X ⟶ Y => genericPoint X ≫ f) := by
  let : X.left.Over S := ⟨X.hom⟩
  let : Y.left.Over S := ⟨Y.hom⟩
  have : IsProper (Y.left ↘ S) := (inferInstance : IsProper Y.hom)
  have : Y.left.IsSeparated := ⟨by rw [← Limits.terminal.comp_from Y.hom]; infer_instance⟩
  intro g
  obtain ⟨f, hf, he⟩ := Scheme.exists_hom_of_valuationRing_stalk (S := S) hv g.left g.w
  exact ⟨Over.homMk f hf.1, Over.OverMorphism.ext he⟩

/-- Restriction of a group-valued morphism to the generic point preserves the group law. -/
def restrict (Y : Over S) [GrpObj Y] : Additive (X ⟶ Y) →+ Additive (generic X ⟶ Y) where
  toFun f := Additive.ofMul (genericPoint X ≫ f.toMul)
  map_zero' := congrArg Additive.ofMul (MonObj.comp_one (genericPoint X))
  map_add' f g := congrArg Additive.ofMul (MonObj.comp_mul (genericPoint X) f.toMul g.toMul)

/-- A proper group over the constant field has exactly as many rational maps from a smooth
integral curve as global morphisms, with their actual pointwise group laws. -/
def restrictionEquiv [S.IsSeparated] (Y : Over S) [GrpObj Y] [IsProper Y.hom]
    (hv : ∀ x : X.left, ValuationRing (X.left.presheaf.stalk x)) :
    Additive (X ⟶ Y) ≃+ Additive (generic X ⟶ Y) :=
  AddEquiv.ofBijective (restrict Y)
    ⟨fun _ _ h => genericPoint_injective Y h, genericPoint_surjective Y hv⟩

end
end Fpt.MilneConstant.ConstantMaps
