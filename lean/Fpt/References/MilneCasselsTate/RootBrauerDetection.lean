import Fpt.References.MilneCasselsTate.RootBrauerClasses

/-! Detection of elliptic two-torsion H² by the arithmetic Brauer classes on
the fields of definition of the nonidentity points. -/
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

private theorem component_zero (r : NonzeroPoints VK) (z : torsionHTwo GK AK 2)
    (zero : rootBrauerClass W r z = 0) :
    stabilizerHTwo (G := GK) r (ellipticPermutationHTwo (G := GK) (V := VK) (three_geometric_nonzero W)
      ((torsionHTwoEquiv GK AK 2) z)) = 0 := by
  have rootZero : rootSignClass W r z = 0 :=
    (signBrauerEquiv (rootField W r)).injective (zero.trans (map_zero _).symm)
  let e := signHTwoCongr (stabilizerAbsoluteGaloisEquiv (stabilizer GK r) (stabilizer_isOpen GK r))
  exact e.injective (rootZero.trans (map_zero e).symm)

/-- Simultaneous restriction to all root fields detects the original
elliptic H² class, including for a reducible two-torsion cubic. -/
theorem rootBrauerClasses_detect (z : torsionHTwo GK AK 2)
    (zero : ∀ r : NonzeroPoints VK, rootBrauerClass W r z = 0) : z = 0 := by
  let e := torsionHTwoEquiv GK AK 2
  have h : e z = 0 := ellipticHTwo_zero_of_stabilizers (G := GK) (V := VK) (three_geometric_nonzero W)
    (e z) (fun r => component_zero W r z (zero r))
  exact e.injective (h.trans (map_zero e).symm)

end
end Fpt.MilneCasselsTate
