import Fpt.References.MilneTate.CupAlternating
import Fpt.References.MilneTate.KummerIndexAll
import Fpt.References.MilneLocalEuler.LocalOrder
import Fpt.References.MilneTate.Definitions

/-! If there is at most one nonidentity rational two-torsion point,
the Kummer subspace is automatically isotropic. Its nonzero vectors,
if any, coincide, and the elliptic cup is alternating. -/
namespace Fpt.MilneTate
open Fpt.MilneDuality Fpt.Kummer Fpt.CompletedPlace Fpt.EllipticGalois
noncomputable section
attribute [local instance] Classical.decEq

private theorem equal_nonzero_of_card_le_two {A : Type*} [Zero A] [Finite A] (h : Nat.card A ≤ 2)
    {x y : A} (hx : x≠0) (hy : y≠0) : x=y := by
  classical
  let : Fintype A := Fintype.ofFinite A
  by_contra hxy
  let s : Finset A := {0,x,y}
  have size : s.card = 3 := by simp [s,hxy,Ne.symm hx,Ne.symm hy]
  have bound : s.card ≤ Fintype.card A := Finset.card_le_univ s
  rw [← Nat.card_eq_fintype_card] at bound
  omega

private local instance placeChar {k : Type} [Field k] [CharP k 3] (p : Place k) :
    CharP (FieldAt p) 3 := charP_of_injective_ringHom (inclusion p).injective 3

theorem kummer_isotropic_of_at_most_two {k : Type} [Field k] [CharP k 3] [Finite k]
    (p : Place k) (E : WeierstrassCurve (FieldAt p)) [E.IsElliptic]
    (few : Nat.card (torsionTwo (Points E (FieldAt p))) ≤ 2) :
    ∀ x ∈ curveKummer E, ∀ y ∈ curveKummer E, ellipticCup E x y = 0 := by
  let : Finite (curveH E) := (Fpt.MilneLocalEuler.elliptic_localH_card p E).1
  have size : Nat.card (curveKummer E) ≤ 2 := (elliptic_localKummer_card p E).le.trans few
  intro x hx y hy
  by_cases xz : x=0
  · simp [xz]
  by_cases yz : y=0
  · simp [yz]
  have e : (⟨x,hx⟩ : curveKummer E) = ⟨y,hy⟩ :=
    equal_nonzero_of_card_le_two size (fun h => xz (congrArg Subtype.val h))
      (fun h => yz (congrArg Subtype.val h))
  rw [show x=y from congrArg Subtype.val e]
  exact ellipticCup_alternating E y

end
end Fpt.MilneTate
