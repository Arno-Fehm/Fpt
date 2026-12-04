import Fpt.References.BrauerReciprocity.FiniteSplitting
import Fpt.References.BrauerReciprocity.GeometricBoundary
import Fpt.References.BrauerReciprocity.GeometricVanishing
import Fpt.References.BrauerReciprocity.ConstantFrobeniusClass
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.GeometricConstantTower

/-! Every continuous Brauer class of a global function field has a
cyclic presentation over a finite extension of the constants. The
global field unit in this presentation has a principal divisor of
degree zero. -/
namespace Fpt.BrauerReciprocity
open Fpt.MilneTate.BrauerStage Fpt.PoonenStoll FunctionField IntermediateField
noncomputable section
set_option maxHeartbeats 1500000
variable (k K : Type) [Field k] [Finite k] [Field K]
  [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
local notation "S" => SeparableClosure K
variable [Algebra k (SeparableClosure K)] [IsScalarTower k K (SeparableClosure K)]

theorem exists_constant_presentation (c : Brauer.Group K) :
    ∃ (n : ℕ+) (x : finiteHTwo (fullConstantDegreeStage k K S n)),
      inflation (fullConstantDegreeStage k K S n) x = c := by
  let A := geometricConstantExtension k K S
  obtain ⟨E,y,rfl⟩ := exists_inflated_class c
  obtain ⟨z,rfl⟩ := project_surjective E y
  obtain ⟨J,_,w,hw,hzero⟩ := finite_boundary_over_subfield A E z
    (fun T => geometricConstantExtension_galoisUnitsH2_eq_zero k K S T)
  let I := A ⊓ J.toIntermediateField
  let e : I →ₐ[K] J := IntermediateField.inclusion (show I ≤ J.toIntermediateField from inf_le_right)
  let : FiniteDimensional K I := FiniteDimensional.of_injective e.toLinearMap e.injective
  obtain ⟨n,hn⟩ := exists_fullConstantDegreeStage_of_finite k K S I inf_le_left
  let C := fullConstantDegreeStage k K S (n : ℕ)
  obtain ⟨a,ha⟩ := comes_from_stage J C w (vanishesOn_of_intersection A C.toIntermediateField J w hn hzero)
  exact ⟨n,a,ha.trans hw⟩

theorem exists_constant_cyclic_unit (c : Brauer.Group K) :
    ∃ (n : ℕ+) (a : Kˣ),
      inflation (fullConstantDegreeStage k K S (n : ℕ))
        (constantFrobeniusClass k K n (Additive.ofMul a)) = c := by
  obtain ⟨n,x,hx⟩ := exists_constant_presentation k K c
  obtain ⟨a,ha⟩ := constantFrobeniusClass_surjective k K n x
  exact ⟨n,a.toMul,(congrArg (inflation (fullConstantDegreeStage k K S n)) ha).trans hx⟩

end
end Fpt.BrauerReciprocity
