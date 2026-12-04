import Fpt.References.MilneTate.LocalHilbertSymbol
import Fpt.References.MilneTate.LocalHilbertComparison

/-! Nondegeneracy of the actual continuous Brauer cup at completed places. -/
namespace Fpt.MilneTate
open Fpt.CompletedPlace Fpt.MilneLocalEuler ClassFieldTheory
noncomputable section

theorem neZero_two_at_place {k : Type} [Field k] [CharP k 3] [Finite k]
    (P : Place k) (L : Type*) [Field L] [Algebra (FieldAt P) L] :
    NeZero (2 : SeparableClosure L) := by
  letI : CharP (FieldAt P) 3 := charP_of_injective_ringHom (inclusion P).injective 3
  letI : CharP L 3 := ((algebraMap (FieldAt P) L).charP_iff_charP 3).mp inferInstance
  exact ⟨fun h => by have := (CharP.cast_eq_zero_iff (SeparableClosure L) 3 2).mp h; omega⟩

theorem squareClassCup_nondegenerate_at_place {k : Type} [Field k] [CharP k 3] [Finite k]
    (P : Place k) (L : Type*) [Field L] [Algebra (FieldAt P) L] [FiniteDimensional (FieldAt P) L]
    : letI := neZero_two_at_place P L
    (∀ a : squareClasses L, (∀ b, squareClassCup L a b = 0) → a = 1) ∧
    (∀ b : squareClasses L, (∀ a, squareClassCup L a b = 0) → b = 1) := by
  letI := neZero_two_at_place P L
  obtain ⟨B,hB⟩ := exists_hilbert_at_place P L
  exact squareClassCup_nondegenerate_of_hilbert B hB

end
end Fpt.MilneTate
