import Fpt.References.MilneCasselsTate.FiniteSelmerCorrection
import Fpt.References.MilneArithmeticDuality

/-! Testing divisibility in Sha by pairing a family of local representatives
of a global half with the two-Selmer group. -/
namespace Fpt.MilneDuality
open Fpt.CharThree Fpt.CompletedPlace Fpt.EllipticGalois Fpt.Kummer
noncomputable section
attribute [local instance] Classical.decEq
variable {k : Type} [Field k] [CharP k 3] [Finite k] (a b : RatFunc k)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

abbrev finiteTatePairing (p : Place k) := (tateSystem k).pairing p ((shortModel a b).map (inclusion p))

private theorem finite_pairing_criterion (ha : a ≠ 0) (S : Finset (Place k))
    (size : Nat.card (∀ p : S, localH a b p) =
      Nat.card (Selmer.relaxedImage (localization a b) (localKummer a b) S) ^ 2)
    (c : ∀ p : Place k, localH a b p) (good : ∀ p ∉ S, c p ∈ localKummer a b p) :
    (∃ t : globalH a b, ∀ p, c p - localization a b p t ∈ localKummer a b p) ↔
      ∀ t ∈ Selmer.group (localization a b) (localKummer a b),
        ∑ p : S, finiteTatePairing a b p (c p) (localization a b p t) = 0 := by
  letI : (shortModel a b).IsElliptic := shortModel_elliptic ha
  letI (p : Place k) : Finite (localH a b p) :=
    (MilneLocalEuler.elliptic_localH_card p ((shortModel a b).map (inclusion p))).1
  let tate := tateSystem k
  exact Selmer.correction_iff_selmer_sum (localization a b) (localKummer a b) S
    (finiteTatePairing a b) (fun p => tate.perfect p _ inferInstance) (tate.reciprocity a b ha)
    (fun p => tate.self_orthogonal p _ inferInstance) size c good

/-- Provided the relaxed localization image has square-root order, a locally
trivial torsor can be halved in Sha exactly when the local representatives of a
global half have zero total Tate pairing with each two-Selmer class. -/
theorem sha_has_half_iff_selmer_sum (ha : a ≠ 0) (x : shaGroup a b)
    {y : HOne (geometricCoboundary (shortModel a b))} (hy : (2:ℕ) • y = x.val)
    (c : ∀ p : Place k, localH a b p)
    (hc : ∀ p, forget (geometricCoboundary ((shortModel a b).map (inclusion p))) (c p) =
      allLocalizations a b y p) (S : Finset (Place k)) (good : ∀ p ∉ S, c p ∈ localKummer a b p)
    (size : Nat.card (∀ p : S, localH a b p) =
      Nat.card (Selmer.relaxedImage (localization a b) (localKummer a b) S) ^ 2) :
    (∃ z : shaGroup a b, (2:ℕ) • z = x) ↔
      ∀ t : selmerGroup a b ha, ∑ p : S, finiteTatePairing a b p (c p) (localization a b p t.val) = 0 := by
  refine (sha_has_half_iff_kummer_correction a b ha x hy c hc).trans
    ((finite_pairing_criterion a b ha S size c good).trans ?_)
  simp only [selmer_eq a b ha, AddSubgroup.mem_toZModSubmodule]
  exact ⟨fun h t => h t.val t.property, fun h t ht => h ⟨t, ht⟩⟩

end
end Fpt.MilneDuality
