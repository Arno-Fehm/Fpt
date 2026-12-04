import Fpt.References.MilneTate.LocalHilbertCriterion
import Fpt.References.MilneTate.LocalHilbertConverse

/-! The characteristic-independent comparison for any quadratic Hilbert pairing. -/
namespace Fpt.MilneTate
open Fpt.MilneLocalEuler ClassFieldTheory
noncomputable section

variable {K : Type*} [Field K] [NeZero (2:SeparableClosure K)]

theorem hilbert_symbol_one_iff_cup_zero (B : HilbertPairing K 2) (hB : B.IsLocalHilbertPairing)
    (a b : squareClasses K) : B a b = 1 ↔ squareClassCup K a b = 0 := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective _ a
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective _ b
  exact (hilbert_symbol_one_iff_binary_norm B hB a b).trans (squareClassCup_zero_iff_norm a b).symm

theorem squareClassCup_nondegenerate_of_hilbert (B : HilbertPairing K 2) (hB : B.IsLocalHilbertPairing) :
    (∀ a : squareClasses K, (∀ b, squareClassCup K a b = 0) → a = 1) ∧
    (∀ b : squareClasses K, (∀ a, squareClassCup K a b = 0) → b = 1) :=
  ⟨fun a h => hB.2.2.1.1 a (fun b => (hilbert_symbol_one_iff_cup_zero B hB a b).mpr (h b)),
   fun b h => hB.2.2.1.2 b (fun a => (hilbert_symbol_one_iff_cup_zero B hB a b).mpr (h a))⟩

end
end Fpt.MilneTate
