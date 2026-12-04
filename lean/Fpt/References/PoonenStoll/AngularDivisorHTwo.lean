import Fpt.References.PoonenStoll.AngularDivisorRestriction
import Fpt.References.PoonenStoll.AngularEvaluationHTwo

/-! Evaluation of a Brauer class at a rational divisor commutes with
restriction and multiplies scalar classes by the degree of the divisor. -/

namespace Fpt.PoonenStoll.EllipticFunction
open Fpt.Kummer Fpt.EllipticGalois Connecting
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1300000
set_option quotPrecheck false
variable {K L : Type} [Field K] [Field L] (W : WeierstrassCurve K) [W.IsElliptic]
local notation "S" => SeparableClosure K
local notation "G" => Gal(SeparableClosure K/K)
variable (z : cocycles (Gal(SeparableClosure K/K)) (Points W (SeparableClosure K)))
variable (D : Divisor.Divisors z)

def divisorHTwo (fixed : ∀ σ : Gal(SeparableClosure K/K), σ • D = D) : hTwo G (torsorFunctionFieldAction W z).Functions →+ Brauer.Group K :=
  mapHTwo (ContinuousMonoidHom.id G) (atTorsorDivisor W z D) continuous_of_discreteTopology
    (atTorsorDivisor_equivariant W z D fixed)

variable (fixed : ∀ σ : Gal(SeparableClosure K/K), σ • D = D)

theorem divisorHTwo_constant (c : Brauer.Group K) :
    divisorHTwo W z D fixed ((torsorFunctionFieldAction W z).constantHTwo c) = Divisor.degree z D • c := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective
    (differential : C(G,Brauer.Scalars K) →+ twoCocycles G (Brauer.Scalars K)).range c
  rw [← map_zsmul]
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  exact ContinuousMap.ext fun s => atTorsorDivisor_constant W z D (u.val s)

variable (ι : K →+* L)
local notation "T" => SeparableClosure L
local notation "WL" => (W.map ι)
local notation "zL" => ((fieldLocalisation W ι).cocycles z)

theorem divisorHTwo_restriction (f : hTwo G (torsorFunctionFieldAction W z).Functions) :
    divisorHTwo WL zL (localDivisor W ι z D) (localDivisor_fixed W ι z D fixed)
      (Brauer.FunctionTransportAlong.onHTwo (twistedTransportAlong W ι z) f) =
      Brauer.restriction ι (divisorHTwo W z D fixed f) := by
  letI := ι.toAlgebra
  letI : Algebra K T := ((algebraMap L T).comp ι).toAlgebra
  let : IsScalarTower K L T := IsScalarTower.of_algebraMap_eq' rfl
  let j : S →ₐ[K] T := IsSepClosed.lift
  let t : Brauer.FunctionTransport j (torsorFunctionFieldAction W z) (torsorFunctionFieldAction WL zL) :=
    twistedTransportAlong W ι z
  exact t.evaluation_restriction (atTorsorDivisor W z D) (atTorsorDivisor WL zL (localDivisor W ι z D))
    (atTorsorDivisor_equivariant W z D fixed) (atTorsorDivisor_equivariant WL zL _ (localDivisor_fixed W ι z D fixed))
    (atTorsorDivisor_local W ι z D) f

end
end Fpt.PoonenStoll.EllipticFunction
