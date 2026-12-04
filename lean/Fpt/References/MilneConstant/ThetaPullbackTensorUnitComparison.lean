module

public import WeilConjectures.AlgebraicGeometry.PullbackTensorComposition
public import WeilConjectures.AlgebraicGeometry.Modules.PullbackUnit
import all WeilConjectures.AlgebraicGeometry.Modules.PullbackFreeCoordinatesNaturality
import Batteries.Tactic.OpenPrivate

/-! Coherence of the pullback comparison with the tensor and unit maps. -/

@[expose] public section

namespace Fpt.MilneConstant

open CategoryTheory AlgebraicGeometry MonoidalCategory Scheme.Modules

universe u
noncomputable section

open private AlgebraicGeometry.Scheme.Modules.unit_comp
  from WeilConjectures.AlgebraicGeometry.Modules.PullbackFreeCoordinatesNaturality

variable {X Y Z : Scheme.{u}}

/-- The pullback composition comparison commutes with the canonical
trivializations of the pullbacks of the unit. -/
theorem pullbackCompOfEq_unit (g : X ⟶ Y) (p : Y ⟶ Z) (r : X ⟶ Z)
    (w : g ≫ p = r) :
    (pullbackCompOfEq g p r w (𝟙_ Z.Modules)).hom ≫ (pullbackObjUnitIso r).hom =
      (pullback g).map (pullbackObjUnitIso p).hom ≫ (pullbackObjUnitIso g).hom :=
  unit_comp p r g w

/-- The pullback composition comparison commutes with the tensorators
for the two pullbacks. -/
theorem pullbackCompOfEq_tensor (g : X ⟶ Y) (p : Y ⟶ Z) (r : X ⟶ Z)
    (w : g ≫ p = r) (L M : Z.Modules) :
    (Functor.Monoidal.μIso (pullback g) ((pullback p).obj L) ((pullback p).obj M)).hom ≫
      (pullback g).map (Functor.Monoidal.μIso (pullback p) L M).hom ≫
      (pullbackCompOfEq g p r w (L ⊗ M)).hom =
    ((pullbackCompOfEq g p r w L).hom ⊗ₘ (pullbackCompOfEq g p r w M).hom) ≫
      (Functor.Monoidal.μIso (pullback r) L M).hom := by
  subst r
  simpa [pullbackCompOfEq, pullbackCongr] using pullbackComp_tensor g p L M

end
end Fpt.MilneConstant
