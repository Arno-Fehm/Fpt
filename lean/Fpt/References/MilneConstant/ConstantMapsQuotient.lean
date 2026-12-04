import Fpt.References.MilneConstant.ConstantMaps
import Mathlib.GroupTheory.QuotientGroup.Defs

/-! Maps of a curve into a proper commutative group modulo constant maps. -/
namespace Fpt.MilneConstant.ConstantMaps
noncomputable section
open CategoryTheory AlgebraicGeometry MonObj
universe u
variable {S : Scheme.{u}} (X A : Over S) [GrpObj A]

/-- Pull back a ground-field point along the structure map of `X`. -/
def constantMap : Additive (Over.mk (𝟙 S) ⟶ A) →+ Additive (X ⟶ A) :=
  ((yonedaMonObj A).map (Over.mkIdTerminal.from X).op).hom.toAdditive

variable [S.IsSeparated] [IsIntegral X.left] [IsProper A.hom]
variable (hv : ∀ x : X.left, ValuationRing (X.left.presheaf.stalk x))

theorem restrict_constant (x : Additive (Over.mk (𝟙 S) ⟶ A)) :
    restrictionEquiv A hv (constantMap X A x) = constantMap (generic X) A x := by
  change Additive.ofMul (genericPoint X ≫ (Over.mkIdTerminal.from X) ≫ x.toMul) =
    Additive.ofMul ((Over.mkIdTerminal.from (generic X)) ≫ x.toMul)
  rw [← Category.assoc, Over.mkIdTerminal.hom_ext (genericPoint X ≫ _) (Over.mkIdTerminal.from _)]

theorem map_constants :
    (constantMap X A).range.map (restrictionEquiv A hv).toAddMonoidHom =
      (constantMap (generic X) A).range := by
  ext x
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, (restrict_constant X A hv c).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨constantMap X A c, ⟨c, rfl⟩, restrict_constant X A hv c⟩

/-- Passing to the quotient by constant points commutes with restriction to the generic point.
This statement applies even when the curve has no rational base point. -/
def quotientConstantsEquiv [IsCommMonObj A] :
    Additive (X ⟶ A) ⧸ (constantMap X A).range ≃+
      Additive (generic X ⟶ A) ⧸ (constantMap (generic X) A).range :=
  QuotientAddGroup.congr _ _ (restrictionEquiv A hv) (map_constants X A hv)

end
end Fpt.MilneConstant.ConstantMaps
