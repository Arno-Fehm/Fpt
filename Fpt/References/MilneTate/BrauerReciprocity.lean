import Fpt.References.MilneTate.BrauerTateSystem
import Fpt.References.MilneTate.LocalKummerOrthogonal

/-! Brauer reciprocity supplies the compatible scalar invariants.
All the elliptic-curve assertions in the Tate system then follow. -/
namespace Fpt.MilneTate
open Fpt.CompletedPlace Fpt.MilneDuality
open Fpt.PoonenStoll Fpt.PoonenStoll.HomogeneousSpace
noncomputable section
variable {k : Type} [Field k] [CharP k 3] [Finite k]
set_option maxHeartbeats 1500000
private local instance placeChar (p : Place k) : CharP (FieldAt p) 3 :=
  charP_of_injective_ringHom (inclusion p).injective 3

/-- Local Tate duality and the elliptic global sum formula, given the
local invariants and the Brauer reciprocity law on the rational function field. -/
def tateSystemOfBrauerReciprocity (r : ReciprocityData k)
    (hinj : ∀ p, Function.Injective (r.invariant p)) : TateSystem k :=
  tateSystemOfInjectiveInvariants r hinj fun p E hE x hx y hy => by
    letI := hE
    exact (congrArg (signToBrauer (FieldAt p)) (localKummer_cup_zero p E (x:=x) (y:=y) hx hy)).trans
      (map_zero (signToBrauer (FieldAt p)))

end
end Fpt.MilneTate
