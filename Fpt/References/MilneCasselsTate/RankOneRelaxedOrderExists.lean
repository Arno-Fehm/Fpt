import Fpt.References.MilneCasselsTate.RankOneRelaxedOrder
import Fpt.References.MilneCasselsTate.TwoTorsionHasse

/-! A finite place detects the nonzero Selmer generator, so any finite
set can be enlarged to achieve exact relaxed image order. -/
namespace Fpt.MilneDuality
open Fpt.CharThree Fpt.CompletedPlace Fpt.MilneSelmer Fpt.MilneCasselsTate
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

variable {k : Type} [Field k] [CharP k 3] [Finite k] (a b : RatFunc k)
local notation "W" => shortModel a b

/-- Every prescribed finite support is contained in a finite set on
which the relaxed localization image has square-root order. -/
theorem exists_rankOne_relaxedImage_card_square (ha : a ≠ 0)
    (size : Nat.card ↥(selmerGroup a b ha) = 2) (t : ↥(selmerGroup a b ha)) (ht : t ≠ 0)
    (S : Finset (Fpt.Place k)) :
    ∃ T : Finset (Fpt.Place k), S ⊆ T ∧ Nat.card (∀ q : T, localH a b q) =
      Nat.card ↥(Selmer.relaxedImage (localization a b) (localKummer a b) T) ^ 2 := by
  let : (shortModel a b).IsElliptic := shortModel_elliptic ha
  have detect : ∃ ν : FinitePlace k, localization a b (some ν) t.val ≠ 0 := by
    by_contra! h
    exact ht (Subtype.ext (twoTorsionHasse W t.val h))
  obtain ⟨ν,hν⟩ := detect
  let bad := ((finite_badPlaces a b).toFinset).image (some : FinitePlace k → Fpt.Place k)
  let T := insert none (insert (some ν) (S ∪ bad))
  have infT : none ∈ T := Finset.mem_insert_self _ _
  have νT : some ν ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  refine ⟨T, fun q hq => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ hq)), rankOne_relaxedImage_card_square a b ha size t ht T
      infT (fun q hq => ?_) (some ν) νT hν⟩
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ ((finite_badPlaces a b).mem_toFinset.mpr hq))))

end
end Fpt.MilneDuality
