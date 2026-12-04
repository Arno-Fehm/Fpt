import Fpt.References.BrauerReciprocity.LocalConstantRoots

/-! Recognize a unit in any finite unramified layer by testing the
canonical valuation in the full geometric coefficient field. -/
namespace Fpt.PoonenStoll
open Fpt.CompletedPlace Fpt.MilneTate.BrauerLocal Fpt.BrauerReciprocity ValuativeRel TauCeti
open scoped PlaceStage
noncomputable section
variable {k : Type} [Field k] [Finite k] (p : Place k)
local instance : ValuativeRel (FieldAt p) := placeValuativeRel p
local instance : IsNonarchimedeanLocalField (FieldAt p) := placeIsLocalField p
local instance : ValuativeRel (SeparableClosure (FieldAt p)) :=
  algebraicExtensionValuativeRel (FieldAt p) (SeparableClosure (FieldAt p))

def IsGeometricUnit (x : SeparableClosure (FieldAt p)) : Prop :=
  valuation (SeparableClosure (FieldAt p)) x = 1

theorem isGeometricUnit_stage_iff (n : ℕ) [NeZero n] (a : unramifiedPlaceStage p n) :
    IsGeometricUnit p (a : SeparableClosure (FieldAt p)) ↔ valuation (unramifiedPlaceStage p n) a = 1 := by
  let U := unramifiedPlaceStage p n
  let S := SeparableClosure (FieldAt p)
  let : ValuativeExtension (FieldAt p) S := algebraicExtension_valuativeExtension (FieldAt p) S
  letI : Algebra U S := U.val.toAlgebra
  let : ValuativeExtension U S := U.val.valuativeExtension
  exact (ValuativeRel.isEquiv ((valuation S).comap (algebraMap U S)) (valuation U)).eq_one_iff_eq_one

end
end Fpt.PoonenStoll
