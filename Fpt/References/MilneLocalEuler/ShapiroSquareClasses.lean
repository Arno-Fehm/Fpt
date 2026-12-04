import Fpt.References.MilneLocalEuler.ShapiroGalois
import Fpt.References.MilneLocalEuler.QuadraticCharacters
import Fpt.References.MilneLocalEuler.SquareClasses

/-! Identification of the stabilizer contributions in continuous Shapiro
with the square classes of the corresponding finite extensions. -/

namespace Fpt.MilneLocalEuler.Shapiro
open Fpt.Kummer MulAction
noncomputable section

variable {K S : Type*} [Field K] [Field S] [Algebra K S] [IsGalois K S]
  [IsSepClosed S] [NeZero (2:S)]

/-- Quadratic characters of an open subgroup classify square classes
of its finite fixed field. -/
def openSubgroupSquareClassEquiv (H : Subgroup Gal(S/K)) (ho : IsOpen (H : Set Gal(S/K))) :
    Character H ≃ squareClasses (IntermediateField.fixedField H) :=
  (characterCongr (openSubgroupGaloisEquiv H ho)).toEquiv.trans
    (squareClassCharacterEquiv (K:=IntermediateField.fixedField H) (S:=S)).toEquiv.symm

theorem card_character_openSubgroup (H : Subgroup Gal(S/K)) (ho : IsOpen (H : Set Gal(S/K))) :
    Nat.card (Character H) = Nat.card (squareClasses (IntermediateField.fixedField H)) :=
  Nat.card_congr (openSubgroupSquareClassEquiv H ho)

theorem card_character_stabilizer {X : Type*} [MulAction Gal(S/K) X] [TopologicalSpace X]
    [DiscreteTopology X] [ContinuousSMul Gal(S/K) X] (x : X)
    (hs : ∀ (E : IntermediateField K S) [FiniteDimensional K E], Nat.card (squareClasses E) = 4) :
    Nat.card (Character (stabilizer Gal(S/K) x)) = 4 := by
  let H := stabilizer Gal(S/K) x
  have ho : IsOpen (H : Set Gal(S/K)) := stabilizer_isOpen _ _
  have := finite_fixedField H ho
  exact (card_character_openSubgroup H ho).trans (hs _)

/-- For a finite Galois set, each orbit contributes the square-class
group of a finite extension. If their common order is `n`, the total
order is `n` to the number of orbits. -/
theorem card_hOne_of_squareClasses (X : Type*) [Finite X] [MulAction Gal(S/K) X]
    [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul Gal(S/K) X]
    (n : ℕ) (hn : n ≠ 0)
    (hs : ∀ (E : IntermediateField K S) [FiniteDimensional K E], Nat.card (squareClasses E) = n) :
    Finite (continuousHOne Gal(S/K) (Functions X)) ∧
      Nat.card (continuousHOne Gal(S/K) (Functions X)) = n ^ Nat.card (orbitRel.Quotient Gal(S/K) X) := by
  have hc (i : orbitRel.Quotient Gal(S/K) X) : Nat.card (Character (stabilizer Gal(S/K) i.out)) = n := by
    let H := stabilizer Gal(S/K) i.out
    have ho : IsOpen (H : Set Gal(S/K)) := stabilizer_isOpen _ _
    have := finite_fixedField H ho
    exact (card_character_openSubgroup H ho).trans (hs _)
  exact card_hOne_of_character_cards _ _ n (fun i => Nat.finite_of_card_ne_zero ((hc i) ▸ hn)) hc

end
end Fpt.MilneLocalEuler.Shapiro
