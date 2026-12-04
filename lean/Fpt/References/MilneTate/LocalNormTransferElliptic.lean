import Fpt.References.MilneTate.OrbitSeparation
import Fpt.References.MilneTate.CupOrbitTransfer
import Fpt.References.MilneTate.CupPermutationPerfect
import Fpt.References.MilneLocalEuler.LocalOrder

/-! Local Hilbert symbols on the finite torsion orbit fields imply perfectness
of the elliptic two-Weil cup as soon as the scalar trace detects one cup. -/
namespace Fpt.MilneTate
open Fpt.MilneLocalEuler Fpt.MilneLocalEuler.Shapiro Fpt.Kummer Fpt.MilneDuality
open Fpt.PoonenStoll.Connecting MulAction ClassFieldTheory
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

private theorem squareClasses_nontrivial_of_four {F : Type*} [Field F]
    (h : Nat.card (squareClasses F) = 4) : Nontrivial (squareClasses F) :=
  not_subsingleton_iff_nontrivial.mp fun hs => by
    have := @Nat.card_unique (squareClasses F) _ hs
    omega

variable {K : Type} [Field K] [CharP K 3]
local notation "G" => Gal(SeparableClosure K/K)

/-- Every scalar trace detecting one quadratic cup gives a perfect elliptic
pairing, provided the base and its finite extensions have the local Hilbert pairing. -/
theorem pairing_bijective_of_local_hilbert
    (card : Nat.card (squareClasses K) = 4)
    (extCard : ∀ (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L],
      Nat.card (squareClasses L) = 4)
    (B : HilbertPairing K 2) (hB : B.IsLocalHilbertPairing)
    (extHilbert : ∀ (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L],
      ∃ C : HilbertPairing L 2, C.IsLocalHilbertPairing)
    (tr : hTwo G MuTwo →+ ZMod 2) (hw : ∃ ξ η : Character G, tr (characterCup ξ η) ≠ 0)
    (E : WeierstrassCurve K) [E.IsElliptic] : Function.Bijective (pairingOfInvariant tr E) := by
  let S := SeparableClosure K
  let : NeZero (2:S) := ⟨fun h => by have := (CharP.cast_eq_zero_iff S 3 2).mp h; omega⟩
  let X := NonzeroPoints (GeometricTwo E)
  have three : Nat.card X = 3 := three_geometric_nonzero E
  let : Finite X := Nat.finite_of_card_ne_zero (three ▸ (by decide : (3:ℕ) ≠ 0))
  let : Fintype X := Fintype.ofFinite X
  let : Finite (curveH E) := (elliptic_hOne_card_of_squareClasses E card extCard).1
  let : Nontrivial (squareClasses K) := squareClasses_nontrivial_of_four card
  let : Fintype (orbitRel.Quotient G X) := Fintype.ofFinite _
  let : ∀ i : orbitRel.Quotient G X, Fintype i.orbit := fun _ => Fintype.ofFinite _
  apply pairing_bijective_of_permutation E tr
  apply permutationCup_radical_zero_of_stabilizers
  intro i χ hχ
  let r := orbitRepresentative i
  let L := IntermediateField.fixedField (stabilizer G r)
  let : FiniteDimensional K L := finite_fixedField _ (stabilizer_isOpen G r)
  let : Nontrivial (squareClasses L) := squareClasses_nontrivial_of_four (extCard L)
  let : NeZero (2 : SeparableClosure L) := ⟨fun h => by
    have := (CharP.cast_eq_zero_iff (SeparableClosure L) 3 2).mp h; omega⟩
  obtain ⟨C,hC⟩ := extHilbert L
  have size : Nat.card i.orbit ≤ 3 := (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans three.le
  exact orbit_character_separates r size card B hB C hC tr hw χ hχ

end
end Fpt.MilneTate
