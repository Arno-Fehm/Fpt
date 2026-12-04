import Fpt.References.PoonenStoll.CompletedRows
import Fpt.References.PoonenStoll.TwistedRestriction

/-! The restriction in the invariant formula is induced by scalar extension
of rational functions on the torsor. -/

namespace Fpt.PoonenStoll.HomogeneousSpace
noncomputable section
open Fpt.CharThree Fpt.CompletedPlace
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
variable {k : Type} [Field k] [CharP k 3] {a b : RatFunc k} (ha : a ≠ 0)

def canonicalTransport (x : shaGroup a b) (v : Place k) : TorsorTransport ha x v := by
  letI : (shortModel a b).IsElliptic := shortModel_elliptic ha
  exact EllipticFunction.twistedTransportAlong (shortModel a b) (inclusion v) (representative a b x)

def canonicalRows (x : shaGroup a b) : FunctionRows a b :=
  completedRows ha x (canonicalTransport ha x)

end
end Fpt.PoonenStoll.HomogeneousSpace
