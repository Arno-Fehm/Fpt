import Fpt.References.BrauerReciprocity.FunctionFieldHasseReduction
import Fpt.References.MilneCasselsTate.TwoTorsionHTwoHasseReduction

/-! Division of everywhere locally trivial elliptic torsors from the
cyclic Hasse norm theorem on their root fields. -/
namespace Fpt.MilneCasselsTate
open Fpt.BrauerReciprocity Fpt.MilneTate.BrauerStage Fpt.CharThree Fpt.Kummer Fpt.EllipticGalois
noncomputable section
attribute [local instance] Classical.decEq
variable {k : Type} [Field k] [CharP k 3] [Finite k]

abbrev FunctionFieldCyclicNorms (k : Type) [Field k] : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L]
    [FunctionField k L] (E : Stage L) [Algebra k E] [IsScalarTower k L E] [IsCyclic Gal(E/L)],
    CyclicStageHasseNorm k L E

theorem functionFieldBrauerDetection_of_cyclic_norms (norms : FunctionFieldCyclicNorms k) :
    FunctionFieldBrauerDetection k := by
  intro L _ _ _ _ _ c hc
  apply brauer_zero_of_cyclic_hasse_norms k L _ c hc
  intro E _ _ _
  exact norms L E

/-- Every Sha class has a half in the Weil–Châtelet group as soon as the
local-to-global norm implication holds on cyclic stages of finite extensions of k(T). -/
theorem sha_divisible_by_two_of_cyclic_hasse_norms (norms : FunctionFieldCyclicNorms k)
    (a b : RatFunc k) (ha : a ≠ 0) (x : shaGroup a b) :
    ∃ y : HOne (geometricCoboundary (shortModel a b)), (2 : ℕ) • y = x.val :=
  sha_divisible_by_two_of_brauer (functionFieldBrauerDetection_of_cyclic_norms norms) a b ha x

end
end Fpt.MilneCasselsTate
