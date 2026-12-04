import Fpt.References.PoonenStoll.FiniteSupportCriterion
import Fpt.References.PoonenStoll.FiniteSupportPlaceStages



/-! Finite support of a Cassels–Tate lift reduces to choosing a local
point where a prescribed finite collection of rational functions has
unit angular component. -/
namespace Fpt.PoonenStoll.HomogeneousSpace
open Fpt.CharThree Fpt.Kummer Fpt.EllipticGalois Fpt.CompletedPlace
open Fpt.MilneTate.BrauerStage Fpt.MilneTate.BrauerLocal Fpt.BrauerReciprocity
open Connecting EllipticFunction ValuativeRel TauCeti
open scoped PlaceStage
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] Classical.decEq
variable {k : Type} [Field k] [CharP k 3] [Finite k] {a b : RatFunc k} (ha : a ≠ 0)

theorem finite_support_of_unit_angular_points (x y : shaGroup a b)
    (points : ∀ A : Finset (globalFunctions a b ha x).Functions, {p | ¬ HasUnitAngularPoint ha x A p}.Finite)
    (f : hTwo Gal(SeparableClosure (RatFunc k)/RatFunc k) (globalFunctions a b ha x).Functions)
    (hf : (globalFunctions a b ha x).principalHTwo f =
      functionBoundary (shortTorsorCoordinates a b ha (representative a b x)) (-y.val)) :
    {p : Place k | Brauer.FunctionTransportAlong.onHTwo (canonicalTransport ha x p) f ≠ 0}.Finite :=
  finite_support_of_unit_angular_points_of_unramified_stages ha x y finite_stage_ramification points f hf

end
end Fpt.PoonenStoll.HomogeneousSpace
