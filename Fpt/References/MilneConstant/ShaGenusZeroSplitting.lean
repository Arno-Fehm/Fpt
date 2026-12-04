import Fpt.References.MilneConstant.ShaGenusZeroOnField
import Fpt.References.MilneConstant.ShaAbsoluteTwistDescent

namespace Fpt.MilneConstant.ShaTate
noncomputable section
open AddCommGroup Fpt.CharThree Fpt.Kummer
attribute [local instance] Classical.decEq
attribute [local irreducible] geometricGenusZeroOnField
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000
variable {k : Type} [Field k] [CharP k 3] [Finite k]
local notation "F" => RatFunc k

/-- In the genus-zero splitting-field case, the two-primary group in Section 3
is finite directly from the arithmetic Selmer bound and restriction. -/
theorem finite_primarySha_of_genus_zero_constant_splitting
    (L : FiniteGaloisIntermediateField (F) (SeparableClosure (F)))
    [Algebra k L] [IsScalarTower k (F) L]
    (a b : F) (ha : a ≠ 0) (changeModel : WeierstrassCurve.VariableChange L)
    (constant : changeModel • (shortModel a b).map (algebraMap (F) L) = constantModel L)
    (genus : geometricGenusZeroOnField k L) : Finite (primarySha a b) := by
  have : CharP L 3 := charP_of_injective_algebraMap (algebraMap k L).injective 3
  apply finite_primarySha_of_absoluteSplit L a b ha changeModel constant
  exact subsingleton_of_geometricGenusZeroOnField k L genus

end
end Fpt.MilneConstant.ShaTate
