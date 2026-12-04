import Fpt.References.BrauerReciprocity.ConstantPresentation
import Fpt.References.BrauerReciprocity.PrincipalSum

/-! Global Brauer reciprocity reduces to the local evaluation of the
cyclic classes attached to arithmetic Frobenius of a constant extension. -/
namespace Fpt.BrauerReciprocity
open Fpt.PoonenStoll Fpt.PoonenStoll.HomogeneousSpace Fpt.CompletedPlace
open Fpt.MilneTate Fpt.MilneTate.BrauerStage FunctionField
noncomputable section
set_option maxHeartbeats 1500000
variable {k : Type} [Field k] [Finite k]

theorem reciprocity_from_constant_class_values
    (inv : ∀ p : Fpt.Place k, Brauer.Group (FieldAt p) →+ QModZ)
    (inj : ∀ p, Function.Injective (inv p))
    (value : ∀ (n : ℕ) [NeZero n] (a : (RatFunc k)ˣ) (p : Fpt.Place k),
      inv p (Brauer.restriction (inclusion p)
        (inflation (fullConstantDegreeStage k (RatFunc k) (SeparableClosure (RatFunc k)) n)
          (constantFrobeniusClass k (RatFunc k) n (.ofMul a)))) =
        ((curvePlace k p).ord (a : RatFunc k) * ((curvePlace k p).deg : ℤ)) •
          (QuotientAddGroup.mk (1 / n : ℚ) : QModZ)) :
    ∃ r : ReciprocityData k, r.invariant = inv := by
  apply reciprocity_of_order_formula inv inj
  intro c
  let K := RatFunc k
  let : Algebra k (SeparableClosure K) := ((algebraMap K (SeparableClosure K)).comp (algebraMap k K)).toAlgebra
  let : IsScalarTower k K (SeparableClosure K) := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨n,a,hn⟩ := exists_constant_cyclic_unit k K c
  refine ⟨a,QuotientAddGroup.mk (1 / (n : ℕ) : ℚ),fun p => ?_⟩
  rw [← hn]
  exact value (n : ℕ) a p

end
end Fpt.BrauerReciprocity
