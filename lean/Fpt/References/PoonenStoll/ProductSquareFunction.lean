import Fpt.References.PoonenStoll.ProductRigidification
import Fpt.References.PoonenStoll.OriginShortTranslation

/-! The relative divisor in the theorem of the square on an elliptic
curve. For a degree-zero divisor, its translate minus itself has Abel
sum zero. Its normalized rational function is additive in that divisor.
This construction applies over the generic field of a second curve. -/

namespace Fpt.PoonenStoll.Divisor
open Fpt.Kummer
noncomputable section
variable {G A : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [DistribMulAction G A]
  (z : cocycles G A)

def squareDifference (P : A) : degreeZero z →+ (abelMap z).ker where
  toFun D := ⟨polarizationDifference z D.val P, by
    change abelMap z (polarizationDifference z D.val P) = 0
    rw [abelMap_polarizationDifference, show degree z D.val = 0 from D.property, zero_zsmul, neg_zero]⟩
  map_zero' := by
    apply Subtype.ext
    apply Subtype.ext
    exact (congrArg (· - (0 : Divisors z)) (map_zero (pullbackTranslation z P))).trans (sub_zero _)
  map_add' D E := by
    apply Subtype.ext
    apply Subtype.ext
    change pullbackTranslation z P (D.val + E.val) - (D.val + E.val) =
      (pullbackTranslation z P D.val - D.val) + (pullbackTranslation z P E.val - E.val)
    rw [map_add]
    abel

theorem squareDifference_principal (P : A) (D : (abelMap z).ker) :
    squareDifference z P D.val = pullbackPrincipal z P D - D := rfl

end
end Fpt.PoonenStoll.Divisor

namespace Fpt.PoonenStoll.PrincipalDivisors
open Fpt.Kummer Fpt.CharThree Divisor EllipticFunction WeierstrassCurve.Affine AngularComponent
noncomputable section
variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K)
  {G : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace W.Point]
  [IsTopologicalAddGroup W.Point] [DistribMulAction G W.Point] (z : cocycles G W.Point)

def squareFunction (P : W.Point) : degreeZero z →+ Additive W.FunctionFieldˣ :=
  (rigidify W).toAdditive.comp ((functionOfPrincipalDivisor W z).comp (squareDifference z P))

theorem squareFunction_divisor (P : W.Point) (D : degreeZero z) :
    toPrincipalIdeal W.CoordinateRing W.FunctionField (squareFunction W z P D).toMul =
      (divisorIdeal W (pullbackTranslation z P D.val - D.val)).toMul := by
  let c := (functionOfPrincipalDivisor W z (squareDifference z P D)).toMul
  exact (principalIdealEquiv_mk W (rigidify W c)).symm.trans <|
    (congrArg (fun q => (principalIdealEquiv W q).val) (mk_rigidify W c)).trans
      (ideal_functionOfPrincipalDivisor W z (squareDifference z P D))

theorem squareFunction_normalized (P : W.Point) (D : degreeZero z) :
    atOrigin W (squareFunction W z P D).toMul = 1 := atOrigin_rigidify W _

end
end Fpt.PoonenStoll.PrincipalDivisors
