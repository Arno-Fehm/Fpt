import Fpt.References.MilneTate.CupFieldNatural
import Fpt.References.MilneTate.CupLocalisation

/-! Brauer reciprocity implies the finite-support sum formula for the
local Tate pairings of restrictions of any two global Kummer classes. -/

namespace Fpt.MilneTate
open Fpt.CharThree Fpt.CompletedPlace Fpt.EllipticGalois Fpt.Kummer Fpt.MilneDuality
open Fpt.PoonenStoll Fpt.PoonenStoll.HomogeneousSpace
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

variable {k : Type} [Field k] [CharP k 3]
private local instance placeChar (v : Place k) : CharP (FieldAt v) 3 :=
  charP_of_injective_ringHom (inclusion v).injective 3

theorem halfClass_injective : Function.Injective halfClass := fun _ _ h =>
  halfEquiv.injective (Subtype.ext h)

/-- Take the same Brauer invariant at each place as in the
homogeneous-space construction of the Cassels–Tate pairing. -/
def placePairings (r : ReciprocityData k) : Pairings k :=
  fun v => pairingOfBrauerInvariant (r.invariant v)

theorem placePairings_natural (r : ReciprocityData k) (v : Place k) :
    FieldNatural (placePairings r v) :=
  fieldNatural_of_brauerInvariant _

private theorem bits_reciprocity {I A : Type*} [AddCommGroup A] {B : I → Type*}
    [∀ i, AddCommGroup (B i)] {res : ∀ i, A →+ B i}
    (r : InvariantData B res) (c : A) (bit : I → ZMod 2)
    (local_eq : ∀ i, halfClass (bit i) = r.invariant i (r.localize c i)) :
    ∃ s : Finset I, (∀ i ∉ s, bit i = 0) ∧ ∑ i ∈ s, bit i = 0 := by
  classical
  let values := r.localize c
  refine ⟨values.support, ?_, ?_⟩
  · intro i hi
    apply halfClass_injective
    rw [local_eq,DFinsupp.notMem_support_iff.mp hi,map_zero,map_zero]
  · apply halfClass_injective
    rw [map_sum,map_zero]
    simp only [local_eq]
    have sum := congrArg (DirectSum.toAddMonoid r.invariant) (DirectSum.sum_support_of values)
    rw [map_sum] at sum
    simpa only [DirectSum.toAddMonoid_of] using sum.trans (r.reciprocity c)

theorem globalReciprocity_of_brauer (r : ReciprocityData k) : GlobalReciprocity (placePairings r) := by
  classical
  intro a b ha x y
  let E := shortModel a b
  let : E.IsElliptic := shortModel_elliptic ha
  let c := ellipticBrauerCup E x y
  let values := r.localize c
  let bit (v : Place k) := placePairings r v (E.map (inclusion v))
    (localization a b v x) (localization a b v y)
  have local_eq (v : Place k) : halfClass (bit v) = r.invariant v (values v) := by
    change halfClass (pairingOfBrauerInvariant (r.invariant v) (E.map (inclusion v))
      ((fieldLocalisation E (inclusion v)).hOneTwo x) ((fieldLocalisation E (inclusion v)).hOneTwo y)) =
      r.invariant v (r.localize c v)
    rw [halfClass_pairingOfBrauerInvariant, ellipticBrauerCup_localisation, r.localize_apply]
  exact bits_reciprocity r c bit local_eq

end
end Fpt.MilneTate
