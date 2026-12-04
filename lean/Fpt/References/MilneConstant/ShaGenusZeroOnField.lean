import Fpt.References.MilneConstant.ShaGenusZero


/-! Restriction descent for a characteristic-three twist with a geometric genus-zero splitting field. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme AddCommGroup
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField
attribute [local instance] Classical.decEq
set_option quotPrecheck false
variable {k : Type} [Field k] [CharP k 3] [Finite k]
local instance splittingGenusAlgebra (k D : Type) [Field k] [Field D] [Algebra k D]
    [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)] :
    Algebra (separableClosure k (SeparableClosure D)) (geometricConstantExtension k D (SeparableClosure D)) :=
  constantAlgebra (K:=D) (separableClosure k (SeparableClosure D))

def geometricGenusZeroOnField (k D : Type) [Field k] [CharP k 3] [Finite k] [Field D]
    [Algebra k D] [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D] : Prop :=
  letI : Algebra k (SeparableClosure D) :=
    ((algebraMap D (SeparableClosure D)).comp (algebraMap k D)).toAlgebra
  letI : IsScalarTower k D (SeparableClosure D) := IsScalarTower.of_algebraMap_eq' rfl
  (geometricCurveModel k D).toBase.genus = 0

theorem subsingleton_of_geometricGenusZeroOnField (k D : Type) [Field k] [CharP k 3]
    [Finite k] [Field D] [CharP D 3] [Algebra k D] [Algebra (RatFunc k) D]
    [IsScalarTower k (RatFunc k) D] [FunctionField k D] (genus : geometricGenusZeroOnField k D) :
    Subsingleton (tateModule 2 (absoluteSha k (constantModel D))) := by
  let : Algebra k (SeparableClosure D) :=
    ((algebraMap D (SeparableClosure D)).comp (algebraMap k D)).toAlgebra
  let : IsScalarTower k D (SeparableClosure D) := IsScalarTower.of_algebraMap_eq' rfl
  exact constantSha_tate_subsingleton_of_genus_zero k D genus

end
end Fpt.MilneConstant.ShaTate
