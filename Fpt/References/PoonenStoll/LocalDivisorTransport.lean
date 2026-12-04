import Fpt.References.PoonenStoll.BaseChangeDivisors
import Fpt.References.PoonenStoll.BoundaryLocalisation
import Fpt.References.PoonenStoll.TwistedRestriction

/-! Transporting a rational function and its point-supported principal
divisor along the same prolongation of a ground-field embedding. -/
namespace Fpt.PoonenStoll.EllipticFunction
open Fpt.EllipticGalois Fpt.Kummer WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine nonZeroDivisors
noncomputable section
attribute [local instance] Classical.decEq

variable {K L : Type*} [Field K] [Field L] (W : WeierstrassCurve K)
  {V : WeierstrassCurve L} (j : K →+* L) (e : W.map j = V)

theorem generator_extend_model (D : FreeAbelianGroup W.toAffine.Point) (f : W.toAffine.FunctionFieldˣ)
    (h : (PrincipalDivisors.divisorIdeal W.toAffine D).toMul =
      toPrincipalIdeal W.toAffine.CoordinateRing W.toAffine.FunctionField f) :
    (PrincipalDivisors.divisorIdeal V.toAffine (FreeAbelianGroup.map (extendGeometricPoint W j e) D)).toMul =
      toPrincipalIdeal V.toAffine.CoordinateRing V.toAffine.FunctionField
        (Units.map (extendFunction W j e).toMonoidHom f) := by
  subst V
  have ep : (extendGeometricPoint W j rfl : W.toAffine.Point → (W.map j).toAffine.Point) =
      PrincipalDivisors.extendPoint W.toAffine j := by
    funext P
    cases P <;> rfl
  rw [ep]
  exact PrincipalDivisors.generator_extend W.toAffine j D f h

variable {K L : Type} [Field K] [Field L] (W : WeierstrassCurve K) [W.IsElliptic]
  (ι : K →+* L) (z : cocycles Gal(SeparableClosure K/K) (Points W (SeparableClosure K)))

/-- Scalar extension on invertible rational functions of the geometric torsor. -/
def localFunction :
    (torsorFunctionFieldAction W z).Functions →+
      (torsorFunctionFieldAction (W.map ι) ((fieldLocalisation W ι).cocycles z)).Functions := by
  letI := ι.toAlgebra
  letI : Algebra K (SeparableClosure L) := ((algebraMap L (SeparableClosure L)).comp ι).toAlgebra
  have : IsScalarTower K L (SeparableClosure L) := IsScalarTower.of_algebraMap_eq' rfl
  let i : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  exact Brauer.FunctionTransport.onFunctions (j := i) (twistedTransportAlong W ι z)

/-- The divisor and rational-function maps used by the local torsor carry
a principal ideal identity to the corresponding identity in the local chart. -/
theorem local_generator (D : Divisor.degreeZero z)
    (f : (torsorFunctionFieldAction W z).Functions)
    (h : (PrincipalDivisors.divisorIdeal (W.toAffine⁄(SeparableClosure K)) D.val).toMul =
      toPrincipalIdeal _ _ f.toMul) :
    (PrincipalDivisors.divisorIdeal ((W.map ι).toAffine⁄(SeparableClosure L))
      ((fieldPresentation W ι z).divisors D).val).toMul =
    toPrincipalIdeal _ _ (localFunction W ι z f).toMul := by
  letI := ι.toAlgebra
  letI : Algebra K (SeparableClosure L) := ((algebraMap L (SeparableClosure L)).comp ι).toAlgebra
  have : IsScalarTower K L (SeparableClosure L) := IsScalarTower.of_algebraMap_eq' rfl
  let i : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  letI := i.toAlgebra
  let WK := W.toAffine⁄(SeparableClosure K)
  let e := geometricModel_map W i
  have eq : (extendGeometricPoint WK i.toRingHom e : _ → _) =
      extendPoints W L (SeparableClosure K) (SeparableClosure L) :=
    funext (extendGeometricPoint_local W (L:=L))
  have res := generator_extend_model WK i.toRingHom e D.val f.toMul h
  rw [eq] at res
  exact res

end
end Fpt.PoonenStoll.EllipticFunction
