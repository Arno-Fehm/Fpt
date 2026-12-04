import Fpt.References.BrauerReciprocity.PrescribedInvariants
import Fpt.References.MilneCasselsTate.LocalTateHalving

/-! The normalized mod-two sum is the sum of invariants of an explicit
finite family of local two-Weil cups. Reciprocity characterizes vanishing
as the existence of a single global scalar class restricting to that family. -/
namespace Fpt.MilneDuality
open Fpt.CharThree Fpt.CompletedPlace Fpt.MilneTate Fpt.PoonenStoll
open scoped DirectSum
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

variable {k : Type} [Field k] [CharP k 3] [Finite k] (a b : RatFunc k)
private local instance placeChar (p : Place k) : CharP (FieldAt p) 3 :=
  charP_of_injective_ringHom (inclusion p).injective 3
local notation "R" => BrauerReciprocity.normalizedReciprocity k

/-- The finite family of local Brauer cups for the given representatives. -/
def halfCupFamily (ha : a ≠ 0) (t : selmerGroup a b ha) (S : Finset (Place k))
    (c : ∀ p : Place k, localH a b p) : ⨁ p : Place k, Brauer.Group (FieldAt p) :=
  ∑ p : S, DirectSum.of (fun v : Place k => Brauer.Group (FieldAt v)) p
    (ellipticBrauerCup ((shortModel a b).map (inclusion p)) (c p) (localization a b p t.val))

theorem halfClass_localHalfSum (ha : a ≠ 0) (t : selmerGroup a b ha) (S : Finset (Place k))
    (c : ∀ p : Place k, localH a b p) :
    halfClass (∑ p : S, finiteTatePairing a b p (c p) (localization a b p t.val)) =
      (R).total (halfCupFamily a b ha t S c) := by
  let E (p : Place k) := (shortModel a b).map (inclusion p)
  let loc (p : Place k) : localH a b p := localization a b p t.val
  let bit (p : S) : ZMod 2 := finiteTatePairing a b p (c p) (loc p)
  let cup (p : S) : Brauer.Group (FieldAt p.val) := ellipticBrauerCup (E p) (c p) (loc p)
  let cups (p : S) : ⨁ v : Place k, Brauer.Group (FieldAt v) :=
    DirectSum.of (fun v : Place k => Brauer.Group (FieldAt v)) p.val (cup p)
  let total := (R).total
  have local_eq (p : S) : halfClass (bit p) = total (cups p) :=
    (halfClass_tateSystem_pairing p.val (E p) (c p) (loc p)).trans
      (DirectSum.toAddMonoid_of (R).invariant p.val (cup p)).symm
  calc
    _ = ∑ p : S, halfClass (bit p) := map_sum halfClass bit Finset.univ
    _ = ∑ p : S, total (cups p) := Finset.sum_congr rfl fun p _ => local_eq p
    _ = (R).total (halfCupFamily a b ha t S c) := (map_sum total cups Finset.univ).symm

/-- Vanishing of the normalized bit sum is precisely global realizability
of its finite family of local Brauer cups. -/
theorem localHalfSum_zero_iff_global_cup (ha : a ≠ 0) (t : selmerGroup a b ha)
    (S : Finset (Place k)) (c : ∀ p : Place k, localH a b p) :
    (∑ p : S, finiteTatePairing a b p (c p) (localization a b p t.val)) = 0 ↔
      ∃ u : Brauer.Group (RatFunc k), (R).localize u = halfCupFamily a b ha t S c := by
  have normalized := halfClass_localHalfSum a b ha t S c
  have global := BrauerReciprocity.global_iff_sum_zero (halfCupFamily a b ha t S c)
  constructor
  · intro h
    exact global.mpr (normalized.symm.trans ((congrArg halfClass h).trans (map_zero halfClass)))
  · intro h
    exact halfClass_injective (normalized.trans ((global.mp h).trans (map_zero halfClass).symm))

end
end Fpt.MilneDuality
