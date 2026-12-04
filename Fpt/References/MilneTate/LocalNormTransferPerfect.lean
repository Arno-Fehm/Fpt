import Fpt.References.MilneTate.LocalNormTransferElliptic
import Fpt.References.MilneTate.LocalHilbertSymbol
import Fpt.References.MilneTate.LocalTrace

/-! Perfectness of the elliptic cup at each place, including the place at infinity. -/
namespace Fpt.MilneTate
open Fpt.MilneLocalEuler Fpt.MilneLocalEuler.Shapiro Fpt.PoonenStoll.Connecting Fpt.CompletedPlace
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
variable {k : Type} [Field k] [CharP k 3] [Finite k]
private local instance placeChar (P : Place k) : CharP (FieldAt P) 3 :=
  charP_of_injective_ringHom (inclusion P).injective 3

/-- On every elliptic curve over a completion, a trace detecting a single
scalar Hilbert cup induces a perfect local Tate pairing. -/
theorem pairing_bijective_at_place (P : Place k)
    (tr : hTwo Gal(SeparableClosure (FieldAt P)/FieldAt P) MuTwo →+ ZMod 2)
    (hw : ∃ ξ η : Character Gal(SeparableClosure (FieldAt P)/FieldAt P), tr (characterCup ξ η) ≠ 0)
    (E : WeierstrassCurve (FieldAt P)) [E.IsElliptic] : Function.Bijective (pairingOfInvariant tr E) := by
  obtain ⟨B,hB⟩ := exists_hilbert_at_place P (FieldAt P)
  exact pairing_bijective_of_local_hilbert (K := FieldAt P)
    (card_squareClasses_extension P (FieldAt P)) (fun L _ => card_squareClasses_extension P L)
    B hB (fun L _ => exists_hilbert_at_place P L) tr hw E

/-- One local trace gives a perfect pairing simultaneously for every elliptic
curve over the completed field. -/
theorem exists_perfect_trace_at_place (P : Place k) :
    ∃ tr : hTwo Gal(SeparableClosure (FieldAt P)/FieldAt P) MuTwo →+ ZMod 2,
      Fpt.MilneDuality.FieldPerfect (pairingOfInvariant tr) := by
  let K := FieldAt P
  let : NeZero (2 : K) := ⟨fun h => by have := (CharP.cast_eq_zero_iff K 3 2).mp h; omega⟩
  let : NeZero (2 : SeparableClosure K) := ⟨fun h => by
    have := (CharP.cast_eq_zero_iff (SeparableClosure K) 3 2).mp h; omega⟩
  have card := card_squareClasses_extension P K
  let : Finite (squareClasses K) := finite_squareClasses_extension P K
  let : Nontrivial (squareClasses K) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨B,hB⟩ := exists_hilbert_at_place P K
  obtain ⟨tr,htr⟩ := exists_local_trace (K := K) B hB
  exact ⟨tr, fun E _ => pairing_bijective_at_place P tr htr E⟩

end
end Fpt.MilneTate
