import Fpt.References.MilneSelmer.DivisorClasses
import Fpt.References.MilneLocalEuler.SquareClasses
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! For the scalar summand of the root-field decomposition, the square
classes on the affine line with even valuations off S have size at most
twice the number of parity patterns on S. -/
namespace Fpt.MilneCasselsTate
open Fpt.MilneLocalEuler Fpt.MilneSelmer IsDedekindDomain Polynomial
noncomputable section
variable (k : Type) [Field k] [CharP k 3] [Finite k]

private theorem constants_surject : Function.Surjective
    (Units.map (Polynomial.C : k →+* k[X]).toMonoidHom) := by
  intro u
  obtain ⟨a, ⟨z, rfl⟩, h⟩ := Polynomial.isUnit_iff.mp u.isUnit
  exact ⟨z, Units.ext h⟩

/-- In the rational base field there is at most one independent quadratic
character for each allowed finite prime and one from the constants. -/
theorem rational_squareClass_bound (S : Finset (HeightOneSpectrum k[X])) :
    Nat.card (evenOutside (RatFunc k) (S : Set (HeightOneSpectrum k[X]))) ≤ 2 ^ (S.card+1) := by
  let C := Units.map (Polynomial.C : k →+* k[X]).toMonoidHom
  let f : squareClasses k →* modSquares k[X]ˣ := QuotientGroup.map _ _ C (by
    rintro _ ⟨a, rfl⟩
    exact ⟨C a, (map_pow C a 2).symm⟩)
  have sur : Function.Surjective f := by
    intro x
    obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective _ x
    obtain ⟨a, rfl⟩ := constants_surject k p
    exact ⟨QuotientGroup.mk a, rfl⟩
  letI : Finite (modSquares k[X]ˣ) := Finite.of_surjective _ sur
  have bound := Nat.card_le_card_of_surjective _ sur
  rw [card_squareClasses_residue k (by rw [ringChar.eq k 3]; decide)] at bound
  calc
    _ ≤ _ := card_evenOutside_of_pid_le (K := RatFunc k) S
    _ ≤ 2 * 2 ^ S.card := Nat.mul_le_mul_right _ bound
    _ = _ := by rw [pow_succ, Nat.mul_comm]

end
end Fpt.MilneCasselsTate
