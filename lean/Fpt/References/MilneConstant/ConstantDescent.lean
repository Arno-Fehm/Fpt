import Fpt.References.MilneConstant.ConstantLocalKernel
import Fpt.References.MilneConstant.UpstairsTate

/-! Descent from the fixed constant curve to the given twist. -/
namespace Fpt.MilneConstant
open WeierstrassCurve Fpt.CharThree Fpt.Kummer
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
variable {k : Type} [Field k] [CharP k 3]
local notation "F" => RatFunc k
variable (L : FiniteGaloisIntermediateField (RatFunc k) (SeparableClosure (RatFunc k)))
  [Algebra k L] [IsScalarTower k (RatFunc k) L]
variable (a b : RatFunc k) (C : VariableChange L)
  (constant : C • (shortModel a b).map (algebraMap (RatFunc k) L) = constantModel L)

include constant in
/-- The only upstairs finiteness needed here concerns the single curve
with coefficients 1 and 0, irrespective of the original coefficients. -/
theorem finite_image_of_finite_constant_local_kernel
    [Finite (locallyTrivialUpstairs (1:F) 0 L)] : Finite (shaRestrictionImage a b L) := by
  have : Finite (locallyTrivialUpstairs a b L) :=
    Finite.of_injective _ (constantLocalKernelEquiv L a b C constant).injective
  exact Finite.of_injective (AddSubgroup.inclusion (shaRestrictionImage_le_locallyTrivialUpstairs a b L))
    (AddSubgroup.inclusion_injective _)

include constant in
/-- For the characteristic-three application, vanishing of the integral
two-adic Tate module of the fixed curve's local kernel suffices. -/
theorem finite_primarySha_of_constant_local_tate (ha : a ≠ 0) [Finite (selmerGroup a b ha)]
    [Subsingleton (AddCommGroup.tateModule 2 (locallyTrivialUpstairs (1:F) 0 L))] :
    Finite (primarySha a b) := by
  let e := AddCommGroup.tateModule.congr (ℓ:=2) (constantLocalKernelEquiv L a b C constant)
  letI : Subsingleton (AddCommGroup.tateModule 2 (locallyTrivialUpstairs a b L)) :=
    e.injective.subsingleton
  exact finite_primarySha_of_locallyTrivialUpstairs_tate a b ha L

end
end Fpt.MilneConstant
