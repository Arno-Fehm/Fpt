import Fpt.References.BrauerReciprocity.LocalPlaces
import Fpt.References.MilneTate.ScalarTrace

/-! Every normalized trace on local scalar cups takes the explicit tame value. -/
namespace Fpt.BrauerReciprocity
open Fpt.CompletedPlace Fpt.MilneTate Fpt.MilneLocalEuler Fpt.MilneLocalEuler.Shapiro
open Fpt.PoonenStoll.Connecting IsLocalRing
noncomputable section
set_option maxHeartbeats 1500000
variable {k : Type} [Field k] [CharP k 3] [Finite k]
private local instance placeChar (P : Place k) : CharP (FieldAt P) 3 :=
  charP_of_injective_ringHom (inclusion P).injective 3

/-- In the order of the square-class cup, the angular unit of the first
argument enters to the order of the second, and conversely with a minus sign. -/
theorem trace_characterCup_tame_at_place (P : Place k)
    (tr : hTwo Gal(SeparableClosure (FieldAt P)/FieldAt P) MuTwo →+ ZMod 2)
    (hw : ∃ ξ η : Character Gal(SeparableClosure (FieldAt P)/FieldAt P), tr (characterCup ξ η) ≠ 0)
    (π : (FieldAt P)ˣ) (hπ : Valued.v (π:FieldAt P) = WithZero.exp (-1:ℤ))
    (u w : (integers (FieldAt P))ˣ) (m n : ℤ) :
    letI := finite_residue_at_place P
    letI := neZero_two_at_place P (FieldAt P)
    tr (characterCup
      (Additive.ofMul (quadraticCharacterMap (S:=SeparableClosure (FieldAt P)) (fieldUnit Valued.v w * π^n)))
      (Additive.ofMul (quadraticCharacterMap (S:=SeparableClosure (FieldAt P)) (fieldUnit Valued.v u * π^m)))) =
      (residueBit _ (angularTame Valued.v u w m n)).toAdd := by
  let K := FieldAt P
  let := finite_residue_at_place P
  let : NeZero (2:K) := ⟨fun h => (by decide : ¬3∣2) ((CharP.cast_eq_zero_iff K 3 2).mp h)⟩
  let := neZero_two_at_place P K
  let : Finite (squareClasses K) := finite_squareClasses_extension P K
  let : Nontrivial (squareClasses K) := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [card_squareClasses_extension P K]; decide)
  let a := fieldUnit Valued.v u * π^m
  let b := fieldUnit Valued.v w * π^n
  let ξ : Character Gal(SeparableClosure K/K) := Additive.ofMul (quadraticCharacterMap (S:=SeparableClosure K) b)
  let η : Character Gal(SeparableClosure K/K) := Additive.ofMul (quadraticCharacterMap (S:=SeparableClosure K) a)
  obtain ⟨B,hB⟩ := exists_hilbert_at_place P K
  have zero : tr (characterCup ξ η) = 0 ↔ characterCup ξ η = 0 :=
    ⟨fun h => Classical.not_not.mp fun hn => characterCup_detected_after_trace B hB tr hw ξ η hn h,
      fun h => by rw [h,map_zero]⟩
  apply (by decide : ∀ x y : ZMod 2, (x=0 ↔ y=0) → x=y)
  change tr (characterCup ξ η) = 0 ↔ _
  rw [zero,← (signToBrauer_injective K).eq_iff, map_zero]
  change squareClassCup K (QuotientGroup.mk a) (QuotientGroup.mk b) = 0 ↔ _
  rw [squareClassCup_zero_iff_tame_at_place P π hπ u w m n,residueBit_toAdd_eq_zero_iff]

end
end Fpt.BrauerReciprocity
