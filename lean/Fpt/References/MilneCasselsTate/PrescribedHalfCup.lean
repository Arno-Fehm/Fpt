import Fpt.References.MilneCasselsTate.LocallyTrivialLift
import Fpt.References.MilneCasselsTate.RankOneComparison

/-! The function lift with prescribed local constants that is needed to
identify the homogeneous-space invariant with the sum for an ambient half. -/
namespace Fpt.MilneDuality

open Fpt.CharThree Fpt.PoonenStoll Fpt.PoonenStoll.HomogeneousSpace
noncomputable section
attribute [local instance] Classical.decEq
variable {k : Type} [Field k] [CharP k 3] [Finite k] (a b : RatFunc k)
local notation "R" => BrauerReciprocity.normalizedReciprocity k

theorem invariantRow_eq_halfSum_iff_cup_lift (ha : a ≠ 0) (x : shaGroup a b)
    (t : selmerGroup a b ha) (S : Finset (Place k)) (c : ∀ p : Place k, localH a b p) :
    invariantRow a b ha x (twoSelmerTorsor a b ha t).val =
      MilneTate.halfClass (∑ p : S, finiteTatePairing a b p (c p) (localization a b p t.val)) ↔
      ∃ f, ((canonicalLocalizations ha x).diagram R).IsLift
        (functionBoundary (shortTorsorCoordinates a b ha (representative a b x))
          (-(twoSelmerTorsor a b ha t).val.val)) f (halfCupFamily a b ha t S c) := by
  have normalized := halfClass_localHalfSum a b ha t S c
  have comparison := invariantRow_eq_total_iff_prescribed_lift a b ha x
    (twoSelmerTorsor a b ha t).val (halfCupFamily a b ha t S c)
  exact ⟨fun h => comparison.mp (h.trans normalized),
    fun h => (comparison.mpr h).trans normalized.symm⟩

end
end Fpt.MilneDuality
