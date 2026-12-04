import Fpt.References.PoonenStoll.HomogeneousSpace
import Fpt.References.PoonenStoll.EllipticBrauerData
import Fpt.References.PoonenStoll.FunctionRestriction

namespace Fpt.PoonenStoll.HomogeneousSpace
noncomputable section
open Fpt.CharThree Fpt.Kummer Fpt.EllipticGalois Fpt.CompletedPlace
open scoped DirectSum
attribute [local instance] Classical.decEq

set_option genSizeOfSpec false
set_option genInjectivity false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {k : Type} [Field k]
local notation "F" => RatFunc k
local notation "Fs" => SeparableClosure F
local notation "G" => Gal(Fs/F)

variable (a b : RatFunc k)
local notation "E" => shortModel a b
local notation "Z" => cocycles G (Points E Fs)
variable {a b}

/-- The localization maps into the completed torsors in the Brauer diagram.
All scalar Brauer groups are continuous H² of the specified field. -/
structure Localizations {z : Z} (t : TorsorCoordinates E z) where
  localModel (v : Place k) : Brauer.FunctionFieldAction (FieldAt v)
    (geometricCurve ((shortModel a b).map (inclusion v))).FunctionField
  transport (v : Place k) : Brauer.FunctionTransportAlong (inclusion v) t.functions (localModel v)
  injective (v : Place k) : Function.Injective (localModel v).constantHTwo

variable {z : cocycles Gal(SeparableClosure (RatFunc k)/RatFunc k)
  (Points (shortModel a b) (SeparableClosure (RatFunc k)))}
variable {t : TorsorCoordinates (shortModel a b) z}

/-- Assemble the exact global row, the completed rows and reciprocity. -/
def Localizations.diagram (l : Localizations (a := a) (b := b) t) (r : ReciprocityData k) :
    BrauerDiagram (Brauer.Group F) (Connecting.hTwo G t.functions.Functions)
      (Connecting.hTwo G t.functions.Classes) (fun v : Place k => Brauer.Group (FieldAt v))
      (fun v : Place k => Connecting.hTwo Gal(SeparableClosure (FieldAt v)/FieldAt v)
        (l.localModel v).Functions) QModZ :=
  { constant := t.functions.constantHTwo
    principal := t.functions.principalHTwo
    exact_global := exact_function_row t
    restrictConstant := r.localize
    restrictFunction := fun v => Brauer.FunctionTransportAlong.onHTwo (l.transport v)
    localConstant := fun v => (l.localModel v).constantHTwo
    local_injective := l.injective
    commutes := fun c v => (congrArg (l.localModel v).constantHTwo (r.localize_apply c v)).trans
      (Brauer.FunctionTransportAlong.onHTwo_constant (l.transport v) c)
    invariant := r.invariant
    reciprocity := r.reciprocity }

/-- Existence of the global and finitely supported local lifts for Sha classes.
The minus sign uses the origin polarization in Abel coordinates. -/
structure TorsorEvaluation (r : ReciprocityData k) (z : Z) where
  coordinates : TorsorCoordinates E z
  places : Localizations (a := a) (b := b) coordinates
  liftable (y : shaGroup a b) :
    functionBoundary coordinates (-y.val) ∈ (places.diagram r).domain

variable {r : ReciprocityData k}

/-- For the fixed torsor z, the value is the sum of the local invariants. -/
def TorsorEvaluation.row (e : TorsorEvaluation (a := a) (b := b) r z) :
    ↥(shaGroup a b) →+ QModZ :=
  (e.places.diagram r).evaluation.comp
    ((-(functionBoundary e.coordinates).comp (shaGroup a b).subtype).codRestrict _ (fun y => by
      change -(functionBoundary e.coordinates y.val) ∈ _
      simpa only [map_neg] using e.liftable y))

theorem TorsorEvaluation.row_eq_sum (e : TorsorEvaluation (a := a) (b := b) r z)
    (y : shaGroup a b) {f c}
    (h : (e.places.diagram r).IsLift (functionBoundary e.coordinates (-y.val)) f c) :
    e.row y = r.total c := by
  unfold TorsorEvaluation.row
  apply (e.places.diagram r).evaluation_eq_of_lift _ (f := f) (c := c)
  change (e.places.diagram r).IsLift (-(functionBoundary e.coordinates y.val)) f c
  simpa only [map_neg] using h

theorem TorsorEvaluation.row_self (e : TorsorEvaluation (a := a) (b := b) r z)
    (x : shaGroup a b) (hx : QuotientAddGroup.mk' _ z = x.val) : e.row x = 0 := by
  have h : (-(functionBoundary e.coordinates).comp (shaGroup a b).subtype) x = 0 := by
    change -(functionBoundary e.coordinates x.val) = 0
    rw [← hx, functionBoundary_self, neg_zero]
  exact ((congrArg (e.places.diagram r).evaluation (Subtype.ext h)).trans
    (e.places.diagram r).evaluation.map_zero)

end
end Fpt.PoonenStoll.HomogeneousSpace
