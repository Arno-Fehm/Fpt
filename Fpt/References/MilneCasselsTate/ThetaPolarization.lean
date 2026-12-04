import Fpt.References.MilneCasselsTate.ThetaGalois
import Fpt.References.MilneCasselsTate.ThetaCupMap

/-! The polarization of the period-index obstruction is the Brauer-valued elliptic Weil cup. -/
namespace Fpt.MilneCasselsTate.Theta
open WeierstrassCurve WeierstrassCurve.Affine Fpt.CharThree Fpt.Kummer Fpt.MilneTate
open Fpt.PoonenStoll Fpt.PoonenStoll.Connecting Fpt.EllipticGalois Fpt.MilneLocalEuler
open scoped WeierstrassCurve.Affine
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
attribute [local instance] Classical.decEq

variable {K : Type} [Field K] [CharP K 3] {a b : K} (ha : a ≠ 0)
local notation "E" => shortModel a b
local notation "S" => SeparableClosure K
local notation "G" => Gal(SeparableClosure K/K)
local notation "A" => Points (shortModel a b) (SeparableClosure K)
local notation "V" => GeometricTwo (shortModel a b)
local notation "j" => algebraMap K S

variable [(shortModel a b).IsElliptic]
set_option synthInstance.maxHeartbeats 150000

private theorem scalarWeil_cup [IsAddKleinFour V] (x y : HOneTwo (geometricCoboundary E)) :
    cup11 («G» := G) («A» := V) (B := V) (C := Brauer.Scalars K)
      (scalarWeil (a:=a) (b:=b)) (scalarWeil_smul (a:=a) (b:=b))
      (hOneTwoEquivContinuous G A x) (hOneTwoEquivContinuous G A y) =
      ellipticBrauerCup E x y := by
  change _ = signToBrauer K (ellipticCup E x y)
  rw [ellipticCup, dif_pos (inferInstance : (E).IsElliptic)]
  rw [twoCup_eq_cup]
  apply cup_postcompose (weilTwo V) (weilTwo_equivariant («G»:=G))
    (show MuTwo →+ Brauer.Scalars K from muTwoSign S) continuous_of_discreteTopology
  exact fun _ _ => rfl

/-- The polar form of the actual obstruction is the Brauer-valued Weil cup. -/
theorem periodIndexObstruction_add (x y : HOneTwo (geometricCoboundary E)) :
    periodIndexObstruction ha (x+y) = periodIndexObstruction ha x + periodIndexObstruction ha y +
      ellipticBrauerCup E y x := by
  letI : IsAddKleinFour V := geometricKlein E
  let v := hOneTwoEquivContinuous G A
  let f := geometricFactors (b := b) ha
  calc
    _ = f.obstruction (v x + v y) := congrArg f.obstruction (v.map_add x y)
    _ = _ := (f.polarization scalarWeil scalarWeil_smul (geometric_commutator ha) (v x) (v y)).trans
      (congrArg (fun c : Brauer.Group K => f.obstruction (v x) + f.obstruction (v y) + c) (scalarWeil_cup y x))

end
end Fpt.MilneCasselsTate.Theta
