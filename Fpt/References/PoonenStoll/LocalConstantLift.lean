import Fpt.References.PoonenStoll.LocalPrincipalLift
import Fpt.References.PoonenStoll.LocalShortCoordinates
import Fpt.References.PoonenStoll.CanonicalEvaluation

/-! Over every completion, a function-field class lifting the Picard
boundary of a locally trivial elliptic class comes from a scalar class. -/
namespace Fpt.PoonenStoll.HomogeneousSpace
noncomputable section
open Fpt.CharThree Fpt.Kummer Fpt.EllipticGalois Fpt.CompletedPlace
open EllipticFunction Connecting
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
variable {K L : Type} [Field K] [Field L] {W : WeierstrassCurve K} [W.IsElliptic]

private theorem restrict_lift_mem_constant_range (ι : K →+* L)
    {z u : cocycles Gal(SeparableClosure K/K) (Points W (SeparableClosure K))}
    (t : TorsorCoordinates W z) (s : TorsorCoordinates (W.map ι) ((fieldLocalisation W ι).cocycles z))
    (ht : t.functions = torsorFunctionFieldAction W z)
    (hs : s.functions = torsorFunctionFieldAction (W.map ι) ((fieldLocalisation W ι).cocycles z))
    (f : hTwo Gal(SeparableClosure K/K) t.functions.Functions)
    (hf : t.functions.principalHTwo f = functionBoundary t (QuotientAddGroup.mk' _ u))
    (hz : (fieldLocalisation W ι).hOne (QuotientAddGroup.mk' _ u) = 0) :
    (canonicalFunctionTransport ι t s ht hs).onHTwo f ∈ s.functions.constantHTwo.range := by
  let d : PrincipalCochainLift t u f := (exists_principalCochainLift t u f hf).some
  let d' := PrincipalCochainLift.localize ι t s ht hs (u:=u) (f:=f) d
  exact PrincipalCochainLift.mem_constant_range s (u:=(fieldLocalisation W ι).cocycles u)
    (f:=(canonicalFunctionTransport ι t s ht hs).onHTwo f) d' hz

variable {k : Type} [Field k] [CharP k 3] {a b : RatFunc k}

/-- Every global lift has a scalar lift at each place, because the second
Sha class is zero after localization there. -/
theorem globalLift_local_constant (ha : a ≠ 0) (x y : shaGroup a b)
    {f : hTwo Gal(SeparableClosure (RatFunc k)/RatFunc k) (globalFunctions a b ha x).Functions}
    (hf : (globalFunctions a b ha x).principalHTwo f =
      functionBoundary (shortTorsorCoordinates a b ha (representative a b x)) (-y.val))
    (v : Place k) :
    Brauer.FunctionTransportAlong.onHTwo (canonicalTransport ha x v) f ∈
      (completedFunctions a b ha x v).constantHTwo.range := by
  letI : (shortModel a b).IsElliptic := shortModel_elliptic ha
  let u := -(representative a b y)
  let t := shortTorsorCoordinates a b ha (representative a b x)
  have represents : QuotientAddGroup.mk' _ u = -y.val :=
    (map_neg _ _).trans (congrArg Neg.neg (representative_spec a b y))
  let s := completedTorsorCoordinates ha x v
  let loc := fieldLocalisation (shortModel a b) (inclusion v)
  have hz : loc.hOne (QuotientAddGroup.mk' _ u) = 0 := by
    rw [represents,map_neg,show loc.hOne y.val = 0 from AddSubgroup.mem_iInf.mp y.property v,neg_zero]
  exact restrict_lift_mem_constant_range (W:=shortModel a b) (u:=u) (inclusion v) t s rfl rfl f
    (hf.trans (congrArg (functionBoundary t) represents.symm)) hz

end
end Fpt.PoonenStoll.HomogeneousSpace
