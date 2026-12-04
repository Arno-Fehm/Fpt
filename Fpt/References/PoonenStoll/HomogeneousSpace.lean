import Fpt.References.PoonenStoll.Alternation
import Fpt.References.PoonenStoll.BrauerEvaluation
import Fpt.References.PoonenStoll.BrauerExact
import Fpt.References.PoonenStoll.DivisorFunctions
import Fpt.References.PoonenStoll.KernelCoefficients
import Fpt.References.PoonenStoll.TorsorFunctions
import Fpt.Section03.General.EllipticLocalisation

/-! The genus-one homogeneous-space formula of Poonen–Stoll, §3.1.
We assemble its three maps: the divisor boundary, the map to rational functions
modulo scalars and the sum of local invariants. The diagonal is already zero at
the first map. Arithmetic duality and the existence of the local/global Brauer
lifts are separate from that calculation. -/

namespace Fpt.PoonenStoll
open Fpt.Kummer Fpt.EllipticGalois
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

namespace HomogeneousSpace
variable {K : Type} [Field K] (W : WeierstrassCurve K)
local notation "Ks" => SeparableClosure K
local notation "G" => Gal(Ks/K)

abbrev geometricCurve := (W.map (algebraMap K Ks)).toAffine

/-- In the trivialization of the torsor, assign its canonical rational function
modulo constants to each point-supported principal divisor. -/
def divisorFunction (z : cocycles G (Points W Ks))
    (ρ : Brauer.FunctionFieldAction K (geometricCurve W).FunctionField) :
    (Divisor.abelMap z).ker →+ ρ.Classes :=
  (PrincipalDivisors.functionClass (geometricCurve W)).comp
    { toFun := fun D => ⟨D.val.val, D.property⟩
      map_zero' := rfl
      map_add' _ _ := rfl }

/-- Geometric compatibility required of a trivialization of the torsor. It is
an equality on rational functions modulo scalars for individual divisors. -/
structure TorsorCoordinates (z : cocycles G (Points W Ks)) where
  functions : Brauer.FunctionFieldAction K (geometricCurve W).FunctionField
  on_principal (σ : G) (D : (Divisor.abelMap z).ker) :
    divisorFunction W z functions
      (Connecting.kernelSmul (Divisor.abelMap z) (Divisor.abelMap_equivariant z) σ D) =
      σ • divisorFunction W z functions D

variable {W}
variable {z : cocycles Gal(SeparableClosure K/K) (Points W (SeparableClosure K))}
variable (t : TorsorCoordinates W z)

/-- The principal-function class associated to a second H¹ class. -/
def functionBoundary : continuousHOne G (Points W Ks) →+ Connecting.hTwo G t.functions.Classes :=
  (Connecting.mapKernelCoeffs (Divisor.abelMap z) (Divisor.abelMap_equivariant z)
    (divisorFunction W z t.functions) continuous_of_discreteTopology t.on_principal).comp
    (ellipticBoundary z)

theorem functionBoundary_self : functionBoundary t (QuotientAddGroup.mk' _ z) = 0 := by
  simp only [functionBoundary, AddMonoidHom.comp_apply, ellipticBoundary_self, map_zero]

theorem functionBoundary_neg_self : functionBoundary t (-(QuotientAddGroup.mk' _ z)) = 0 := by
  rw [map_neg, functionBoundary_self, neg_zero]

/-- Exactness of the functions row in the Brauer diagram comes from the
coefficient sequence of this very torsor. -/
theorem exact_function_row :
    t.functions.constantHTwo.range = t.functions.principalHTwo.ker :=
  Connecting.range_mapHTwo_eq_ker t.functions.constants t.functions.modConstants
    t.functions.constants_equivariant t.functions.modConstants_equivariant
    t.functions.constants_injective t.functions.modConstants_surjective t.functions.constants_exact

end HomogeneousSpace
end
end Fpt.PoonenStoll
