import Fpt.References.PoonenStoll.LocalShortCoordinates
import Fpt.References.BrauerReciprocity.LocalConstantRoots

import Fpt.References.PoonenStoll.LocalConstantLift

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

/-- At this place there is a rational point of the torsor at which every
given function has unit angular component whenever it descends to an
unramified layer. The same point is used for the entire finite collection. -/
def HasUnitAngularPoint (x : shaGroup a b) (A : Finset (globalFunctions a b ha x).Functions)
    (p : Place k) : Prop := by
  letI : (shortModel a b).IsElliptic := shortModel_elliptic ha
  let W := (shortModel a b).map (inclusion p)
  let z := Divisor.localPointCocycle a b (representative a b x) p
  let K := RatFunc k
  let L := FieldAt p
  letI algL : Algebra K L := (inclusion p).toAlgebra
  letI algS : Algebra K (SeparableClosure L) := ((algebraMap L (SeparableClosure L)).comp (inclusion p)).toAlgebra
  let h : @IsScalarTower K L (SeparableClosure L) algL.toSMul (Algebra.toSMul : SMul L _) algS.toSMul :=
    IsScalarTower.of_algebraMap_eq' rfl
  let j : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  let T : Brauer.FunctionTransport j (globalFunctions a b ha x) (torsorFunctionFieldAction W z) :=
    canonicalTransport ha x p
  exact ∃ P : Points W (SeparableClosure L), Divisor.IsFixedPoint z P ∧ ∀ f ∈ A,
    ∀ (n : ℕ) [NeZero n] (d : (unramifiedPlaceStage p n)ˣ),
    (d.val : SeparableClosure L) = (atTorsorPoint W z P (T.onFunctions f)).toMul.val →
      valuation (unramifiedPlaceStage p n) d.val = 1

end
end Fpt.PoonenStoll.HomogeneousSpace
