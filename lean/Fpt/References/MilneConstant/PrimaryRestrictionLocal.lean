import Fpt.References.MilneConstant.UpstairsTate

/-! Primary restriction over the rational function field satisfies the local conditions at every place upstairs. -/
namespace Fpt.MilneConstant
open Fpt.CharThree Fpt.Kummer Fpt.EllipticGalois AddCommGroup
noncomputable section
attribute [local instance] Classical.decEq
variable {k : Type} [Field k] [CharP k 3]
variable (L : FiniteGaloisIntermediateField (RatFunc k) (SeparableClosure (RatFunc k)))
    [Algebra k L] [IsScalarTower k (RatFunc k) L]
variable (a b : RatFunc k)

theorem primaryRestriction_range_le_local :
    (primaryRestriction (k := k) a b L).range ≤ locallyTrivialUpstairs (k := k) a b L := by
  intro y hy
  obtain ⟨x,hx⟩ := hy
  have inImage : restrictHOne L.fixingSubgroup x.val.val ∈ shaRestrictionImage (k := k) a b L :=
    AddSubgroup.mem_map_of_mem _ x.val.property
  have localClass := shaRestrictionImage_le_locallyTrivialUpstairs (k := k) a b L inImage
  exact hx ▸ localClass

end
end Fpt.MilneConstant
