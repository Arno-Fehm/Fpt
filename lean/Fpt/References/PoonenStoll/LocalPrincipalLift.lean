import Fpt.References.PoonenStoll.LocalDivisorTransport
import Fpt.References.PoonenStoll.PrincipalCochainLift

/-! A lift by rational functions and divisors localizes on the elliptic
torsor itself. This uses the same prolongation for all three cochains. -/
namespace Fpt.PoonenStoll.HomogeneousSpace
open Fpt.EllipticGalois Fpt.Kummer EllipticFunction Connecting
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 125000
variable {K L : Type} [Field K] [Field L] {W : WeierstrassCurve K} [W.IsElliptic]
  (ι : K →+* L)
  {z : cocycles Gal(SeparableClosure K/K) (Points W (SeparableClosure K))}
  (t : TorsorCoordinates W z)
  (s : TorsorCoordinates (W.map ι) ((fieldLocalisation W ι).cocycles z))
  (ht : t.functions = torsorFunctionFieldAction W z)
  (hs : s.functions = torsorFunctionFieldAction (W.map ι) ((fieldLocalisation W ι).cocycles z))

def canonicalFunctionTransport : Brauer.FunctionTransportAlong ι t.functions s.functions :=
  ht.symm ▸ hs.symm ▸ twistedTransportAlong W ι z

def PrincipalCochainLift.localize {u : cocycles Gal(SeparableClosure K/K) (Points W (SeparableClosure K))}
    {f : hTwo Gal(SeparableClosure K/K) t.functions.Functions} (d : PrincipalCochainLift t u f) :
    PrincipalCochainLift s ((fieldLocalisation W ι).cocycles u)
      ((canonicalFunctionTransport ι t s ht hs).onHTwo f) := by
  cases t with
  | mk ρ eρ =>
  cases s with
  | mk η eη =>
  change ρ = _ at ht
  change η = _ at hs
  subst ρ
  subst η
  letI := ι.toAlgebra
  letI : Algebra K (SeparableClosure L) := ((algebraMap L (SeparableClosure L)).comp ι).toAlgebra
  have : IsScalarTower K L (SeparableClosure L) := IsScalarTower.of_algebraMap_eq' rfl
  let i : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  let transport : Brauer.FunctionTransport i (torsorFunctionFieldAction W z)
      (torsorFunctionFieldAction (W.map ι) ((fieldLocalisation W ι).cocycles z)) :=
    twistedTransportAlong W ι z
  let m := fieldPresentation W ι z
  let r : Gal(SeparableClosure L/L) →ₜ* Gal(SeparableClosure K/K) := ⟨m.group,m.group_continuous⟩
  let D := mapOneCochains r m.divisors m.divisors_continuous d.divisors
  let b := mapTwoCocycles r transport.onFunctions continuous_of_discreteTopology
      transport.onFunctions_equivariant d.functions
  refine { divisors := D, projects := ?_, functions := b, divisor_eq := ?_, function_class := ?_ }
  · intro g
    change Divisor.abelMap _ (m.divisors (d.divisors (r g))) = _
    rw [m.commutes,d.projects]
    rfl
  · intro g h
    have diff : (differential D).val (g,h) = m.divisors ((differential d.divisors).val (r g,r h)) :=
      (congrArg (fun q => (q : twoCocycles _ _).val (g,h))
        (mapTwoCocycles_differential r m.divisors m.divisors_continuous m.divisors_equivariant d.divisors)).symm
    rw [diff]
    exact (local_generator W ι z _ _ (d.divisor_eq (r g) (r h)).symm).symm
  · exact (congrArg transport.onHTwo d.function_class)

end
end Fpt.PoonenStoll.HomogeneousSpace
