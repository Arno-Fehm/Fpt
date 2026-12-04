import Fpt.References.BrauerReciprocity.TameGlobalTrace
import Fpt.References.MilneTate.LocalTrace
import Fpt.References.MilneTate.BrauerKummer
import Fpt.References.MilneTate.LocalHilbertConverse

/-! The quadratic norm equations fail at an even finite set of places.
The finite set includes the place at infinity whenever its local
Hilbert norm symbol is nontrivial. -/

namespace Fpt.BrauerReciprocity
open Fpt.CompletedPlace Fpt.MilneTate Fpt.MilneLocalEuler Fpt.MilneLocalEuler.Shapiro
open Fpt.PoonenStoll.Connecting
noncomputable section
set_option maxHeartbeats 1500000
variable {k : Type} [Field k] [CharP k 3] [Finite k]
private local instance placeChar (P : Place k) : CharP (FieldAt P) 3 :=
  charP_of_injective_ringHom (inclusion P).injective 3

theorem rationalSquareSymbols_zero_iff_norm (P : Place k) (a b : (RatFunc k)ˣ) :
    rationalSquareSymbols a b P = 0 ↔ ∃ x y : FieldAt P,
      inclusion P (b:RatFunc k) = x^2-inclusion P (a:RatFunc k)*y^2 := by
  let K := FieldAt P
  let : NeZero (2:K) := ⟨fun h => by have := (CharP.cast_eq_zero_iff K 3 2).mp h; omega⟩
  let := neZero_two_at_place P K
  let : Finite (squareClasses K) := finite_squareClasses_extension P K
  let : Nontrivial (squareClasses K) := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [card_squareClasses_extension P K]; decide)
  obtain ⟨H,hH⟩ := exists_hilbert_at_place P K
  obtain ⟨tr,htr⟩ := exists_local_trace (K:=K) H hH
  let ξ := localUnitCharacter P (Additive.ofMul b)
  let η := localUnitCharacter P (Additive.ofMul a)
  let M := Units.map (inclusion P).toMonoidHom
  have detect : tr (characterCup ξ η) = 0 ↔ characterCup ξ η = 0 :=
    ⟨fun e => Classical.not_not.mp (fun h => characterCup_detected_after_trace H hH tr htr ξ η h e),
      fun e => e ▸ map_zero _⟩
  have scalar : characterCup ξ η = 0 ↔ squareClassCup K (QuotientGroup.mk (M a)) (QuotientGroup.mk (M b)) = 0 := by
    change characterCup ξ η = 0 ↔ signToBrauer K (characterCup ξ η)=0
    rw [← (signToBrauer K).map_zero, (signToBrauer_injective K).eq_iff]
  exact (congrArg (· = 0) (local_characterCup_eq_symbol P tr htr a b).symm).to_iff.trans
    (detect.trans (scalar.trans (squareClassCup_zero_iff_norm (M a) (M b))))

/-- Quadratic Hilbert reciprocity as a finite parity statement with
no assumptions on a family of invariants. -/
theorem even_norm_obstructions (a b : (RatFunc k)ˣ) :
    ∃ S : Finset (Place k), Even S.card ∧ ∀ P, P ∈ S ↔
      ¬∃ x y : FieldAt P, inclusion P (b:RatFunc k) = x^2-inclusion P (a:RatFunc k)*y^2 := by
  classical
  let h := rationalSquareSymbols a b
  refine ⟨h.support, ?_, ?_⟩
  · have one (P : Place k) (mem : P ∈ h.support) : h P = 1 :=
      (by decide : ∀ i : ZMod 2, i≠0 → i=1) _ (Finsupp.mem_support_iff.mp mem)
    have eq : (∑ P ∈ h.support, h P) = (h.support.card : ZMod 2) := by
      rw [Finset.sum_congr rfl one,Finset.sum_const, nsmul_one]
    have sum : (∑ P ∈ h.support, h P) = 0 := quadratic_product_formula a b
    exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff ..).mp (eq.symm.trans sum))
  · intro P
    exact Finsupp.mem_support_iff.trans (rationalSquareSymbols_zero_iff_norm P a b).not

end
end Fpt.BrauerReciprocity
