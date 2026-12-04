import Fpt.References.PoonenStoll.CochainFormula
import Fpt.References.PoonenStoll.EllipticTorsors

/-! Specialization of the homogeneous-space evaluation to the canonical
descent actions on the rational functions of each global and completed torsor. -/

namespace Fpt.PoonenStoll.HomogeneousSpace
noncomputable section
open Fpt.CharThree Fpt.CompletedPlace
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
variable {k : Type} [Field k] [CharP k 3] {a b : RatFunc k} (ha : a ≠ 0)

/-- Scalar extension over the chosen embedding of separable closures, required
to commute with descent on rational functions. -/
abbrev TorsorTransport (x : shaGroup a b) (v : Place k) :=
  Brauer.FunctionTransportAlong (inclusion v) (globalFunctions a b ha x)
    (completedFunctions a b ha x v)

def completedRows (x : shaGroup a b) (transport : ∀ v, TorsorTransport ha x v) :
    FunctionRows a b where
  functions := globalFunctions a b ha x
  localFunctions := completedFunctions a b ha x
  transport := transport

end
end Fpt.PoonenStoll.HomogeneousSpace
