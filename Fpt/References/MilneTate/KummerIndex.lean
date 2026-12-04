import Fpt.References.MilneTate.KummerIndexAll

/-! Specializations of the local Kummer index to the characteristic-three
short equations and their base changes used in the manuscript. -/
namespace Fpt.MilneTate
noncomputable section
open Fpt.Kummer Fpt.CharThree Fpt.CompletedPlace Fpt.EllipticGalois
attribute [local instance] Classical.decEq

variable {k : Type} [Field k] [CharP k 3] [Finite k]

theorem short_finiteTwoIndex (P : Place k) (a b : FieldAt P) (ha : a ≠ 0) :
    HasFiniteTwoIndex (Points (shortModel a b) (FieldAt P)) := by
  let : CharP (FieldAt P) 3 := charP_of_injective_ringHom (inclusion P).injective 3
  let : (shortModel a b).IsElliptic := shortModel_elliptic ha
  exact elliptic_finiteTwoIndex P (shortModel a b)

theorem short_localKummer_card (P : Place k) (a b : FieldAt P) (ha : a ≠ 0) :
    Nat.card (forget (geometricCoboundary (shortModel a b))).ker =
      Nat.card (torsionTwo (Points (shortModel a b) (FieldAt P))) := by
  let : CharP (FieldAt P) 3 := charP_of_injective_ringHom (inclusion P).injective 3
  let : (shortModel a b).IsElliptic := shortModel_elliptic ha
  exact elliptic_localKummer_card P (shortModel a b)

/-- Global coefficients and the inclusion into the completion, in the notation
used for the quadratic twists. -/
theorem short_mapped_localKummer_card (P : Place k) (a b : RatFunc k) (ha : a ≠ 0) :
    Nat.card (forget (geometricCoboundary ((shortModel a b).map (inclusion P)))).ker =
      Nat.card (torsionTwo (Points ((shortModel a b).map (inclusion P)) (FieldAt P))) := by
  let C (E : WeierstrassCurve (FieldAt P)) : Prop :=
    Nat.card (forget (geometricCoboundary E)).ker = Nat.card (torsionTwo (Points E (FieldAt P)))
  exact (congrArg C (shortModel_map (inclusion P) a b)).mpr
    (short_localKummer_card P _ _ ((map_ne_zero (inclusion P)).mpr ha))

theorem localKummer_card_of_no_two (P : Place k) (E : WeierstrassCurve (FieldAt P)) [E.IsElliptic]
    (h : Nat.card (torsionTwo (Points E (FieldAt P))) = 1) :
    Nat.card (forget (geometricCoboundary E)).ker = 1 :=
  (elliptic_localKummer_card P E).trans h

end
end Fpt.MilneTate
