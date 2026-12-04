import Fpt.References.PoonenStoll.BoundaryOnFunctions
import Fpt.References.PoonenStoll.LiftRepresentative

/-! Representatives for a lift of the Picard boundary of a point cocycle
and the local constant-class criterion when that cocycle is a coboundary. -/
namespace Fpt.PoonenStoll.HomogeneousSpace
noncomputable section
open Fpt.Kummer Fpt.EllipticGalois
open scoped nonZeroDivisors
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] {W : WeierstrassCurve K}
local notation "Ks" => SeparableClosure K
local notation "G" => Gal(SeparableClosure K/K)
variable {z : cocycles Gal(SeparableClosure K/K) (Points W (SeparableClosure K))}
variable (t : TorsorCoordinates W z)

structure PrincipalCochainLift (u : cocycles G (Points W Ks)) (f : Connecting.hTwo G t.functions.Functions) where
  divisors : C(G, Divisor.degreeZero z)
  projects : ∀ g, Divisor.abelMap z (divisors g) = u.val g
  functions : Connecting.twoCocycles G t.functions.Functions
  divisor_eq : ∀ σ τ : G, toPrincipalIdeal (geometricCurve W).CoordinateRing (geometricCurve W).FunctionField
    (functions.val (σ,τ)).toMul = (PrincipalDivisors.divisorIdeal (geometricCurve W)
      ((Connecting.differential divisors).val (σ,τ)).val).toMul
  function_class : QuotientAddGroup.mk' _ functions = f

theorem exists_principalCochainLift (u : cocycles G (Points W Ks)) (f : Connecting.hTwo G t.functions.Functions)
    (lift : t.functions.principalHTwo f = functionBoundary t (QuotientAddGroup.mk' _ u)) :
    Nonempty (PrincipalCochainLift t u f) := by
  let π := Divisor.abelMap z
  let onto := Divisor.abelMap_surjective z
  let d : C(G, Divisor.degreeZero z) := ⟨fun g => (onto (u.val g)).choose,
    (continuous_of_discreteTopology (f:=fun P => (onto P).choose)).comp u.property.1⟩
  have proj (g : G) : π (d g) = u.val g := (onto (u.val g)).choose_spec
  let Δ := Connecting.liftDefect π (Divisor.abelMap_equivariant z) u d proj
  let bdy := Connecting.mapKernelCocycles π (Divisor.abelMap_equivariant z)
    (divisorFunction W z t.functions) continuous_of_discreteTopology t.on_principal Δ
  have eq : t.functions.principalHTwo f = QuotientAddGroup.mk' _ bdy := by
    apply lift.trans
    exact congrArg (Connecting.mapKernelCoeffs π (Divisor.abelMap_equivariant z)
      (divisorFunction W z t.functions) continuous_of_discreteTopology t.on_principal)
      (Connecting.connectingCocycles_eq π (Divisor.abelMap_equivariant z) onto u d proj)
  obtain ⟨f',hf',values⟩ := Connecting.exists_representative_lifting t.functions.modConstants
    t.functions.modConstants_surjective t.functions.modConstants_equivariant f bdy eq
  refine ⟨⟨d,proj,f',?_,hf'⟩⟩
  intro σ τ
  let D : π.ker := ⟨Δ.val.val (σ,τ),Δ.property σ τ⟩
  have ep : (PrincipalDivisors.functionClass (geometricCurve W) ⟨D.val.val,D.property⟩).toMul =
      QuotientGroup.mk (f'.val (σ,τ)).toMul := (values (σ,τ)).symm
  exact ((PrincipalDivisors.functionClass_eq_mk _ _ _).mp ep).symm

theorem PrincipalCochainLift.mem_constant_range {u : cocycles G (Points W Ks)}
    {f : Connecting.hTwo G t.functions.Functions} (lift : PrincipalCochainLift t u f)
    (zero : QuotientAddGroup.mk' (geometricCoboundary W).range u = 0) :
    f ∈ t.functions.constantHTwo.range := by
  rw [exact_function_row t]
  change t.functions.principalHTwo f = 0
  have h := functionBoundary_eq_of_lift t u lift.divisors lift.projects lift.functions lift.divisor_eq
  exact (congrArg t.functions.principalHTwo lift.function_class).symm.trans
    (h.symm.trans ((congrArg (functionBoundary t) zero).trans (map_zero _)))

end
end Fpt.PoonenStoll.HomogeneousSpace
