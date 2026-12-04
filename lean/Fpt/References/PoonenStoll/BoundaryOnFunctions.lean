import Fpt.References.PoonenStoll.HomogeneousSpace

/-! Computing the principal-function boundary from a specified divisor lift.
Equality of fractional ideals is sufficient to identify the resulting class
in continuous H² of functions modulo constants. -/

namespace Fpt.PoonenStoll.HomogeneousSpace
noncomputable section
open Fpt.Kummer Fpt.EllipticGalois
open scoped nonZeroDivisors
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] {W : WeierstrassCurve K}
local notation "Ks" => SeparableClosure K
local notation "G" => Gal(Ks/K)
variable {z : cocycles Gal(SeparableClosure K/K) (Points W (SeparableClosure K))}
variable (t : TorsorCoordinates W z)

/-- In the Brauer diagram the class of any function cocycle realizing the
divisor differential maps to the boundary of the given point class. -/
theorem functionBoundary_eq_of_lift (y : cocycles G (Points W Ks))
    (d : C(G, Divisor.degreeZero z)) (hd : ∀ σ, Divisor.abelMap z (d σ) = y.val σ)
    (f : Connecting.twoCocycles G t.functions.Functions)
    (hf : ∀ σ τ : G, toPrincipalIdeal (geometricCurve W).CoordinateRing
      (geometricCurve W).FunctionField ((f.val (σ,τ)).toMul) =
      (PrincipalDivisors.divisorIdeal (geometricCurve W)
        ((Connecting.differential d).val (σ,τ)).val).toMul) :
    functionBoundary t (QuotientAddGroup.mk' _ y) =
      t.functions.principalHTwo (QuotientAddGroup.mk' _ f) := by
  let Δ := Connecting.liftDefect (Divisor.abelMap z) (Divisor.abelMap_equivariant z) y d hd
  have h := Connecting.connectingCocycles_eq (Divisor.abelMap z) (Divisor.abelMap_equivariant z)
    (Divisor.abelMap_surjective z) y d hd
  change Connecting.mapKernelCoeffs _ _ _ _ _ (Connecting.connectingCocycles _ _ _ y) = _
  rw [h, Connecting.mapKernelCoeffs_mk]
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  apply ContinuousMap.ext
  rintro ⟨σ, τ⟩
  let D : (Divisor.abelMap z).ker := ⟨Δ.val.val (σ,τ), Δ.property σ τ⟩
  change (PrincipalDivisors.functionClass (geometricCurve W) ⟨D.val.val, D.property⟩).toMul =
    QuotientGroup.mk (f.val (σ,τ)).toMul
  exact (PrincipalDivisors.functionClass_eq_mk _ _ _).mpr (hf σ τ).symm

end
end Fpt.PoonenStoll.HomogeneousSpace
