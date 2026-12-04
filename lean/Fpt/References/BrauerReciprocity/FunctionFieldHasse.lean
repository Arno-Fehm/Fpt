import Fpt.References.BrauerReciprocity.FunctionFieldHasseReduction
import Nyll.ClassFieldTheory.Theorems.FunctionField.HasseNorm

/-! Brauer classes on a function field over a finite field are detected by its
place completions. `cyclicStageHasseNorm` specializes the local-to-global
implication of Nyll's `ClassFieldTheory.FunctionField.cyclicHasseNormTheorem`
to finite cyclic stages of the separable closure. The deduction of Brauer
injectivity from this implication is in `FunctionFieldHasseReduction`. -/
namespace Fpt.BrauerReciprocity
open Fpt.PoonenStoll Fpt.MilneTate.BrauerStage
open scoped AlgebraicCurve.Place
noncomputable section
variable (k K : Type) [Field k] [Finite k] [Field K]
  [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]

theorem cyclicStageHasseNorm (E : Stage K) [Algebra k E] [IsScalarTower k K E] [IsCyclic Gal(E/K)] :
    CyclicStageHasseNorm k K E := fun a =>
  (_root_.ClassFieldTheory.FunctionField.cyclicHasseNormTheorem k K E a).mpr

/-- Local-global injectivity for continuous H² of the scalar group over
any finite extension of k(T), including all places above infinity. -/
theorem brauer_zero_of_all_completions (c : Brauer.Group K)
    (h : ∀ v : AlgebraicCurve.Place k K, Brauer.restriction (algebraMap K v.adicCompletion) c = 0) :
    c = 0 := by
  apply brauer_zero_of_cyclic_hasse_norms k K _ c h
  intro E _ _ _
  exact cyclicStageHasseNorm k K E

end
end Fpt.BrauerReciprocity
