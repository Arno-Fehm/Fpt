import Fpt.References.MilneCasselsTate.LocalTateHalving

/-! When the two-Selmer group has order two, a single local Tate sum
decides whether an ambient half can be corrected into Sha. -/
namespace Fpt.MilneDuality
open Fpt.CharThree Fpt.CompletedPlace Fpt.EllipticGalois Fpt.Kummer
noncomputable section
attribute [local instance] Classical.decEq
private theorem all_zero_iff_generator {A D : Type*} [Zero A] [Zero D]
    (rank : Nat.card A = 2) (t : A) (ht : t ≠ 0) (f : A → D) (h0 : f 0 = 0) :
    (∀ u, f u = 0) ↔ f t = 0 := by
  refine ⟨fun h => h t, fun h u => ?_⟩
  obtain ⟨v, _, exhaustive⟩ := (Nat.card_eq_two_iff' (0 : A)).mp rank
  by_cases hu : u = 0
  · exact (congrArg f hu).trans h0
  · exact (congrArg f ((exhaustive u hu).trans (exhaustive t ht).symm)).trans h

variable {k : Type} [Field k] [CharP k 3] [Finite k] (a b : RatFunc k)

set_option maxHeartbeats 1500000 in
theorem sha_has_half_iff_generator_sum (ha : a ≠ 0) (x : shaGroup a b)
    {y : HOne (geometricCoboundary (shortModel a b))} (hy : (2:ℕ) • y = x.val)
    (c : ∀ p : Place k, localH a b p)
    (hc : ∀ p, forget (geometricCoboundary ((shortModel a b).map (inclusion p))) (c p) =
      allLocalizations a b y p) (S : Finset (Place k)) (good : ∀ p ∉ S, c p ∈ localKummer a b p)
    (size : Nat.card (∀ p : S, localH a b p) =
      Nat.card (Selmer.relaxedImage (localization a b) (localKummer a b) S) ^ 2)
    (rank : Nat.card (selmerGroup a b ha) = 2) (t : selmerGroup a b ha) (ht : t ≠ 0) :
    (∃ z : shaGroup a b, (2:ℕ) • z = x) ↔
      ∑ p : S, finiteTatePairing a b p (c p) (localization a b p t.val) = 0 := by
  refine (sha_has_half_iff_selmer_sum a b ha x hy c hc S good size).trans
    (all_zero_iff_generator rank t ht (fun s : selmerGroup a b ha =>
      ∑ p : S, finiteTatePairing a b p (c p) (localization a b p s.val)) ?_)
  exact Finset.sum_eq_zero fun p _ => (congrArg (finiteTatePairing a b p (c p))
    (map_zero (localization a b p))).trans (map_zero _)

end
end Fpt.MilneDuality
