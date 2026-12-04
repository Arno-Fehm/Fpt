import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.IsSepClosed

/-! The finite constant field on which the square of arithmetic Frobenius
is the arithmetic Frobenius of the new ground field. -/
namespace Fpt.MilneConstant.TateGraph
noncomputable section

variable (k K : Type) [Field k] [Finite k] [CharP k 3]
    [Field K] [Algebra k K] [IsAlgClosure k K]

local instance quadraticTatePrime : Fact (Nat.Prime 3) := ⟨by decide⟩

abbrev QuadraticConstantField := FiniteField.Extension k 3 2

local notation "l" => QuadraticConstantField k

instance quadraticConstantFieldChar : CharP l 3 :=
  charP_of_injective_algebraMap (algebraMap k l).injective 3

instance quadraticConstantFieldFintype : Fintype l := Fintype.ofFinite l

private def quadraticConstantEmbedding : l →ₐ[k] K := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  exact IsAlgClosed.lift

instance quadraticConstantFieldAlgebra : Algebra l K :=
  (quadraticConstantEmbedding k K).toRingHom.toAlgebra

instance quadraticConstantFieldTower : IsScalarTower k l K :=
  IsScalarTower.of_algebraMap_eq fun x => ((quadraticConstantEmbedding k K).commutes x).symm

instance quadraticConstantFieldSepClosure : IsSepClosure l K := by
  have closed : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  have algebraicOverBase : Algebra.IsAlgebraic k K := IsAlgClosure.isAlgebraic
  have alg : Algebra.IsAlgebraic l K := Algebra.IsAlgebraic.tower_top (K := k) l
  have : IsAlgClosure l K := ⟨closed, alg⟩
  infer_instance

def quadraticConstantFieldFrobenius : K ≃ₐ[l] K :=
  FiniteField.frobeniusAlgEquivOfAlgebraic l K

/-- Over the quadratic extension, arithmetic Frobenius acts by the square
of the cardinality of the original constants. -/
theorem quadraticConstantField_frobenius_apply (x : K) :
    quadraticConstantFieldFrobenius k K x = x ^ (Nat.card k)^2 := by
  rw [quadraticConstantFieldFrobenius, FiniteField.frobeniusAlgEquivOfAlgebraic_apply, Fintype.card_eq_nat_card,
    FiniteField.natCard_extension]

end
end Fpt.MilneConstant.TateGraph
