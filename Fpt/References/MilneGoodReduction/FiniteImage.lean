import Fpt.Section03.General.Kummer
import Fpt.Section03.General.AlternatingObstruction

/-! The finite reduction argument for the good local Kummer condition.
If reduction is injective on rational two-torsion, its finite image already
gives a lower bound for the index of doubling. No lifting of residue points
or divisibility of the full reduction kernel is necessary. -/

namespace Fpt.MilneGoodReduction
open Fpt.Kummer
noncomputable section
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)

/-- Reduction modulo two onto the image of a homomorphism. -/
def modTwoToImage : modTwo A →+ modTwo f.range :=
  QuotientAddGroup.map _ _ f.rangeRestrict (by
    rintro _ ⟨x,rfl⟩
    exact ⟨f.rangeRestrict x, (map_nsmul f.rangeRestrict 2 x).symm⟩)

theorem modTwoToImage_surjective : Function.Surjective (modTwoToImage f) := by
  intro c
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective (nsmulAddMonoidHom (α := f.range) 2).range c
  obtain ⟨P,rfl⟩ := f.rangeRestrict_surjective t
  exact ⟨QuotientAddGroup.mk' _ P,rfl⟩

/-- A nonzero two-torsion point with nonzero reduction stays visible in
the two-torsion of the finite image of reduction. -/
def torsionToImage : torsionTwo A →+ torsionTwo f.range :=
  (f.rangeRestrict.comp (torsionTwo A).subtype).codRestrict _ (fun x => by
    change 2 • f.rangeRestrict x.val = 0
    rw [← map_nsmul, show 2 • x.val = 0 from x.property, map_zero])

theorem torsionToImage_injective (h : ∀ x : A, 2 • x = 0 → f x = 0 → x = 0) :
    Function.Injective (torsionToImage f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact Subtype.ext (h x.val x.property (congrArg (fun y : torsionTwo f.range => y.val.val) hx))

/-- Torsion injects into the finite image and the quotient by doubling
surjects onto its quotient by doubling. Within that finite group the two
cardinalities agree. -/
theorem card_twoTorsion_le_modTwo [Finite B] [Finite (modTwo A)]
    (h : ∀ x : A, 2 • x = 0 → f x = 0 → x = 0) :
    Nat.card (torsionTwo A) ≤ Nat.card (modTwo A) := by
  calc
    Nat.card (torsionTwo A) ≤ Nat.card (torsionTwo f.range) :=
      Nat.card_le_card_of_injective _ (torsionToImage_injective f h)
    _ = Nat.card (modTwo f.range) := (Fpt.Selmer.card_modTwo f.range).symm
    _ ≤ Nat.card (modTwo A) := Nat.card_le_card_of_surjective _ (modTwoToImage_surjective f)

end
end Fpt.MilneGoodReduction
