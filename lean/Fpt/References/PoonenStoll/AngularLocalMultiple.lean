import Fpt.References.PoonenStoll.AngularDivisorHTwo

/-! A scalar representative of a localized function class becomes the
restriction of a global scalar after multiplication by the degree of an
invariant divisor. -/

namespace Fpt.PoonenStoll.EllipticFunction
open Fpt.Kummer Fpt.EllipticGalois Connecting
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1300000
set_option quotPrecheck false
variable {K L : Type} [Field K] [Field L] (W : WeierstrassCurve K) [W.IsElliptic]
  (z : cocycles Gal(SeparableClosure K/K) (Points W (SeparableClosure K)))
  (D : Divisor.Divisors z) (fixed : ∀ σ : Gal(SeparableClosure K/K), σ • D = D)
  (ι : K →+* L)
local notation "WL" => (W.map ι)
local notation "zL" => ((fieldLocalisation W ι).cocycles z)

theorem degree_local_scalar (f : hTwo Gal(SeparableClosure K/K) (torsorFunctionFieldAction W z).Functions)
    (c : Brauer.Group L) (lift : (torsorFunctionFieldAction WL zL).constantHTwo c =
      Brauer.FunctionTransportAlong.onHTwo (twistedTransportAlong W ι z) f) :
    Divisor.degree z D • c = Brauer.restriction ι (divisorHTwo W z D fixed f) := by
  let DL := localDivisor W ι z D
  have hD := localDivisor_fixed W ι z D fixed
  exact (congrArg (· • c) (degree_localDivisor W ι z D).symm).trans <|
    (divisorHTwo_constant WL zL DL hD c).symm.trans <|
    (congrArg (divisorHTwo WL zL DL hD) lift).trans (divisorHTwo_restriction W z D fixed ι f)

end
end Fpt.PoonenStoll.EllipticFunction
