import Fpt.References.MilneTate.CupElliptic
import Fpt.References.MilneTate.CupInvariant
import Fpt.References.MilneTate.Definitions

/-! Applying one local invariant to the elliptic two-Weil cup gives the
naturality in the two-torsion representation required by Milne's local
Tate system. -/

namespace Fpt.MilneTate
open Fpt.MilneDuality Fpt.PoonenStoll Fpt.PoonenStoll.Connecting
noncomputable section
attribute [local instance] Classical.decEq

variable {K : Type} [Field K] [CharP K 3]
local notation "G" => Gal(SeparableClosure K/K)

/-- Evaluate the cup using a chosen local invariant on two-sign classes. -/
def pairingOfInvariant (inv : hTwo G MuTwo →+ ZMod 2) (E : WeierstrassCurve K) :
    TatePairing E := by
  let p : curveH E →+ curveH E →+ ZMod 2 := {
    toFun := fun x => inv.comp (ellipticCup E x)
    map_zero' := by ext y; simp
    map_add' := fun x x' => AddMonoidHom.ext fun y => by simp }
  exact ((AddMonoidHom.toZModLinearMapEquiv 2).toAddMonoidHom.comp p).toZModLinearMap 2

theorem fieldNatural_of_invariant (inv : hTwo G MuTwo →+ ZMod 2) :
    FieldNatural (pairingOfInvariant inv) := by
  intro E E' h h' e he x y
  letI := h
  letI := h'
  exact congrArg inv (ellipticCup_transport E E' e he x y)

/-- Pair the two classes using the two-torsion part of a Brauer invariant. -/
def pairingOfBrauerTwoInvariant (inv : Fpt.Kummer.torsionTwo (Brauer.Group K) →+ ZMod 2)
    (E : WeierstrassCurve K) : TatePairing E :=
  pairingOfInvariant (inv.comp (signToBrauerTwo K)) E

theorem fieldNatural_of_brauerTwoInvariant (inv : Fpt.Kummer.torsionTwo (Brauer.Group K) →+ ZMod 2) :
    FieldNatural (pairingOfBrauerTwoInvariant inv) :=
  fieldNatural_of_invariant _

/-- Local Tate pairing formed with the usual ℚ/ℤ-valued local invariant. -/
def pairingOfBrauerInvariant (inv : Brauer.Group K →+ HomogeneousSpace.QModZ)
    (E : WeierstrassCurve K) : TatePairing E :=
  pairingOfBrauerTwoInvariant (invariantOnTwo inv) E

theorem fieldNatural_of_brauerInvariant (inv : Brauer.Group K →+ HomogeneousSpace.QModZ) :
    FieldNatural (pairingOfBrauerInvariant inv) :=
  fieldNatural_of_invariant _

theorem halfClass_pairingOfBrauerInvariant (inv : Brauer.Group K →+ HomogeneousSpace.QModZ)
    (E : WeierstrassCurve K) (x y : curveH E) :
    halfClass (pairingOfBrauerInvariant inv E x y) = inv (ellipticBrauerCup E x y) :=
  halfClass_invariantOnTwo inv _

end
end Fpt.MilneTate
