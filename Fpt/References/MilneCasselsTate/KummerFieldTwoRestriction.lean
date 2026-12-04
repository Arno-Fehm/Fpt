import Fpt.References.MilneCasselsTate.KummerTorsionCoefficients
import Fpt.References.MilneCasselsTate.KummerLocalisation
import Fpt.References.MilneSelmer.GoodPlaces

/-! Naturality of the ordinary two-torsion coefficient description of the
finite-level Kummer obstruction under a field embedding. -/
namespace Fpt.MilneCasselsTate
open Fpt.PoonenStoll.Connecting Fpt.EllipticGalois Fpt.Kummer Fpt.CompletedPlace Fpt.CharThree
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000
variable {K B : Type} [Field K] [Field B] (W : WeierstrassCurve K)
local notation "A" => Points W (SeparableClosure K)

theorem restrict_fieldTwo (i : K →+* B) (z : torsionHTwo Gal(SeparableClosure K/K) A 2) :
    mapHTwo (fieldRestriction i) (fieldTwo W i) continuous_of_discreteTopology
      (fieldTwo_equivariant W i) (torsionHTwoEquiv Gal(SeparableClosure K/K) A 2 z) =
    torsionHTwoEquiv Gal(SeparableClosure B/B) (Points (W.map i) (SeparableClosure B)) 2 (restrictKummerObstruction W i 2 z) := by
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective (kernelDifferential _ _).range z
  rfl

end
end Fpt.MilneCasselsTate
