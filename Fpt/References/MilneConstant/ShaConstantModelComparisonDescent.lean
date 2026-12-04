import Fpt.References.MilneConstant.ShaConstantModelComparisonData
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.GeometricConstantBaseChange

/-! Descent of the properly compactified geometric curve with respect
to the algebraic closure of its full finite constant field. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve FunctionField
noncomputable section
set_option quotPrecheck false

section General
variable {c D S : Type} [Field c] [Finite c] [Field D] [Field S] [IsSepClosed S]
  [Algebra c D] [Algebra D S] [Algebra c S] [IsScalarTower c D S]
  (M₀ : CurveModel c D) [GeometricallyIntegral M₀.toBase]

theorem nonempty_constantModelDescent : Nonempty (ConstantModelDescent M₀ (separableClosure c S)) := by
  obtain ⟨M,geom,e,he,germ⟩ :=
    exists_geometricConstantBaseChangeCurveModel (Ω:=S) M₀.toBase (arithmeticGenericSource M₀)
      (arithmeticGenericSource_comp M₀)
  exact ⟨⟨M,geom,e,he,germ⟩⟩

end General

variable (k D : Type) [Field k] [Finite k] [Field D] [Algebra k D]
  [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
  [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
local notation "S" => SeparableClosure D
local notation "c₀" => algebraicClosure k D
local notation "M₀" => arithmeticFullConstantModel k D

/-- The smaller arithmetic field and its full finite constant field yield
the same geometric constants and the same function field inside S. -/
def geometricFullConstantDescent [GeometricallyIntegral (M₀).toBase] :
    ConstantModelDescent (M₀) (geometricConstantsOverFull k D) := by
  letI : Finite (c₀) := finite_fullConstants k D
  apply Classical.choice
  rw [geometricConstantsOverFull_eq]
  exact nonempty_constantModelDescent (M₀)

end
end Fpt.MilneConstant.ShaTate
