import Fpt.References.BrauerReciprocity.ScalarHThreeGeometric
import Fpt.References.BrauerReciprocity.ScalarHThreeArithmetic
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-! # Vanishing of scalar (H^3) over (k(T))

The kernel of the arithmetic degree fixes the algebraic closure of the finite
constant field. Apply geometric vanishing and the resolution of the procyclic
quotient to the multiplicative group of the actual separable closure. -/

open TauCeti TauCeti.ContCohomology FunctionField Fpt.PoonenStoll

namespace Fpt.BrauerReciprocity

noncomputable section

/-- Scalar degree-three vanishing for a global function field with full finite constants. -/
theorem scalar_hThree_of_full_constants (k K : Type) [Field k] [Finite k] [Field K]
    [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
    (full : ∀ x : K, IsSeparable k x → x ∈ (algebraMap k K).range) :
    Subsingleton (continuousCohomology 3
      (ofDiscreteModule ℤ Gal(SeparableClosure K/K) (Brauer.Scalars K))) := by
  let Ω := SeparableClosure K
  letI : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact scalar_hThree_of_geometric_vanishing k K full (scalar_geometric_vanishing k K)

/-- For each finite constant field the scalar obstruction in degree three
vanishes over its rational-function field. -/
theorem scalar_hThree_ratFunc (k : Type) [Field k] [Finite k] :
    Subsingleton (continuousCohomology 3 (ofDiscreteModule ℤ
      Gal(SeparableClosure (RatFunc k)/RatFunc k) (Brauer.Scalars (RatFunc k)))) := by
  apply scalar_hThree_of_full_constants k (RatFunc k)
  intro f hf
  by_contra h
  have hnc : ¬ ∃ a : k, f = RatFunc.C a := fun ⟨a, e⟩ ↦ h ⟨a, e.symm⟩
  exact f.transcendental_of_ne_C hnc hf.isIntegral.isAlgebraic

end
end Fpt.BrauerReciprocity
