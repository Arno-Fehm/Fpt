import Fpt.References.MilneCasselsTate.ScalarStabilizerRestriction
import Fpt.References.MilneCasselsTate.KummerTorsionCoefficients
import Fpt.References.MilneSelmer.GlobalRootClasses
import Fpt.References.MilneTate.BrauerKummer
import Fpt.References.MilneTate.CupRestriction
import Fpt.References.MilneTate.LocalNormTransferClosures

/-! Embed degree-two elliptic two-torsion cohomology in the two-torsion
of the Brauer groups of the fields of the nonidentity geometric points. -/
namespace Fpt.MilneCasselsTate
open Fpt.Kummer Fpt.EllipticGalois Fpt.MilneSelmer Fpt.MilneLocalEuler Fpt.MilneTate
open Fpt.PoonenStoll Fpt.PoonenStoll.Connecting MulAction
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000

variable {K : Type} [Field K] [CharP K 3] (W : WeierstrassCurve K) [W.IsElliptic]
local notation "GK" => Gal(SeparableClosure K/K)
local notation "AK" => Points W (SeparableClosure K)
local notation "VK" => GeometricTwo W

private local instance nonzeroTwo {F : Type} [Field F] [CharP F 3] :
    NeZero (2 : SeparableClosure F) :=
  ⟨fun h => by have := (CharP.cast_eq_zero_iff (SeparableClosure F) 3 2).mp h; omega⟩

private local instance finitePoints : Finite (NonzeroPoints VK) :=
  Nat.finite_of_card_ne_zero ((three_geometric_nonzero W).trans_ne (by decide))
private local instance pointsFintype : Fintype (NonzeroPoints VK) := Fintype.ofFinite _

/-- The sign-valued class on the stabilizer, expressed on the canonical
absolute Galois group of the field of definition of the point. -/
def rootSignClass (r : NonzeroPoints VK) : torsionHTwo GK AK 2 →+
    hTwo Gal(SeparableClosure (rootField W r)/rootField W r) MuTwo :=
  permutationSignVia (three_geometric_nonzero W) r
    (stabilizerAbsoluteGaloisEquiv _ (stabilizer_isOpen GK r)) (torsionHTwoEquiv GK AK 2).toAddMonoidHom

/-- The corresponding arithmetic Brauer class is killed by two. -/
def rootBrauerClass (r : NonzeroPoints VK) :
    torsionHTwo GK AK 2 →+ torsionTwo (Brauer.Group (rootField W r)) :=
  (signBrauerEquiv (rootField W r)).toAddMonoidHom.comp (rootSignClass W r)

end
end Fpt.MilneCasselsTate
