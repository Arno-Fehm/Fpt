import Fpt.References.MilneConstant.ShaGeometricKummer
import Fpt.References.MilneConstant.ConstantDescent
import Fpt.References.MilneSelmer.Finiteness

/-! End-to-end use of geometric Kummer realization in the characteristic-three application. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open AddCommGroup Fpt.CharThree Fpt.Kummer
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000

/-- Use the scalar map on the separable closure induced from the given embedding of
the constants into the function field. -/
def geometricKummerOnField (k E : Type) [Field k] [Field E] [Algebra k E] : Prop :=
  letI : Algebra k (SeparableClosure E) :=
    ((algebraMap E (SeparableClosure E)).comp (algebraMap k E)).toAlgebra
  LevelwiseGeometricKummer k (E:=E)

private theorem subsingleton_of_geometricKummerOnField (k E : Type) [Field k] [Finite k]
    [Field E] [CharP k 3] [CharP E 3] [Algebra k E] [Algebra (RatFunc k) E]
    [IsScalarTower k (RatFunc k) E] [FunctionField k E] (realize : geometricKummerOnField k E) :
    Subsingleton (tateModule 2 (absoluteSha k (constantModel E))) := by
  letI : Algebra k (SeparableClosure E) :=
    ((algebraMap E (SeparableClosure E)).comp (algebraMap k E)).toAlgebra
  letI : IsScalarTower k E (SeparableClosure E) := IsScalarTower.of_algebraMap_eq' rfl
  exact subsingleton_constantSha_tate_of_geometric_Kummer k realize

variable {k : Type} [Field k] [CharP k 3] [Finite k]
local notation "F" => RatFunc k

/-- Once the geometric characters of the constant curve on the splitting field are
realized, restriction descent gives finiteness of the two-primary Sha used for the twist. -/
theorem finite_primarySha_of_geometric_Kummer
    (L : FiniteGaloisIntermediateField F (SeparableClosure F)) [Algebra k L] [IsScalarTower k F L]
    (a b : F) (ha : a ≠ 0) (C : WeierstrassCurve.VariableChange L)
    (constant : C • (shortModel a b).map (algebraMap F L) = constantModel L)
    (realize : geometricKummerOnField k L) : Finite (primarySha a b) := by
  have : CharP L 3 := charP_of_injective_algebraMap (algebraMap k L).injective 3
  have : Finite (selmerGroup a b ha) := Fpt.MilneSelmer.finite_global_selmer a b ha
  have : Subsingleton (tateModule 2 (absoluteSha k (constantModel L))) :=
    subsingleton_of_geometricKummerOnField k L realize
  have : Subsingleton (tateModule 2 (locallyTrivialUpstairs (1:F) 0 L)) :=
    (tateModule.congr (ℓ:=2) (constantKernelEquivSha L)).injective.subsingleton
  exact finite_primarySha_of_constant_local_tate L a b C constant ha

end
end Fpt.MilneConstant.ShaTate
