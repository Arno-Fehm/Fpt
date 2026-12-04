import Fpt.References.MilneLocalEuler.EllipticFixed
import Fpt.References.MilneLocalEuler.LocalFields
import Fpt.References.MilneLocalEuler.PermutationSplittingOrder
import Fpt.References.MilneLocalEuler.ShapiroSquareClasses

/-! The local order formula for any elliptic curve over a completion of
the rational function field in characteristic three. It applies at finite
places and at infinity, without a reduction hypothesis. -/
namespace Fpt.MilneLocalEuler
noncomputable section
open Fpt.Kummer Fpt.CompletedPlace Fpt.EllipticGalois Shapiro
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

variable {K : Type} [Field K] [CharP K 3]

/-- The calculation only needs the four square classes of the base field
and of its finite extensions inside the separable closure. -/
theorem elliptic_hOne_card_of_squareClasses (W : WeierstrassCurve K) [W.IsElliptic]
    (base : Nat.card (squareClasses K) = 4)
    (extensions : ∀ (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L],
      Nat.card (squareClasses L) = 4) :
    Finite (HOneTwo (geometricCoboundary W)) ∧ Nat.card (HOneTwo (geometricCoboundary W)) =
      Nat.card (torsionTwo (Points W K)) ^ 2 := by
  let S := SeparableClosure K
  let G := Gal(S/K)
  let V := GeometricTwo W
  let : NeZero (2:S) := ⟨fun h => by have := (CharP.cast_eq_zero_iff S 3 2).mp h; omega⟩
  have three := three_geometric_nonzero W
  let : Finite (NonzeroPoints V) := Nat.finite_of_card_ne_zero (three ▸ (by decide : (3:ℕ) ≠ 0))
  let : Fintype (NonzeroPoints V) := Fintype.ofFinite _
  have ground : Nat.card (Character G) = 4 :=
    (Nat.card_congr ((squareClassCharacterEquiv (K:=K) (S:=S)).toEquiv.trans Additive.ofMul)).symm.trans base
  have localCards (x : NonzeroPoints V) : Nat.card (Character (MulAction.stabilizer G x)) = 4 :=
    card_character_stabilizer (K:=K) (S:=S) x extensions
  obtain ⟨finiteH,cardH⟩ := hOne_order_of_character_cards G V three ground localCards
  let e := hOneTwoEquivContinuous G (Points W S)
  let : Finite (continuousHOne G V) := finiteH
  exact ⟨Finite.of_injective _ e.injective,
    (Nat.card_congr e.toEquiv).trans (cardH.trans (congrArg (· ^ 2) (Nat.card_congr (rationalTwoEquivFixed W)).symm))⟩

/-- The cardinal of the local degree-one cohomology is the square of the
number of rational two-torsion points. -/
theorem elliptic_localH_card {k : Type} [Field k] [CharP k 3] [Finite k]
    (P : Place k) (W : WeierstrassCurve (FieldAt P)) [W.IsElliptic] :
    Finite (HOneTwo (geometricCoboundary W)) ∧ Nat.card (HOneTwo (geometricCoboundary W)) =
      Nat.card (torsionTwo (Points W (FieldAt P))) ^ 2 := by
  let : CharP (FieldAt P) 3 := charP_of_injective_ringHom (inclusion P).injective 3
  exact elliptic_hOne_card_of_squareClasses W (card_squareClasses_extension P (FieldAt P))
    (fun L _ => card_squareClasses_extension P L)

end
end Fpt.MilneLocalEuler
