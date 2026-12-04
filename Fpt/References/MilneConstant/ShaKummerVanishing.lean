import Fpt.References.MilneConstant.ShaKummerDescent

/-! The geometric Kummer realization criterion is also necessary: if the
arithmetic Tate module vanishes, each locally soluble cocycle tower is
itself represented by divisions of rational points, without denominators. -/
namespace Fpt.MilneConstant.ShaTate
open AddCommGroup Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer
noncomputable section
attribute [local instance] Classical.decEq
variable (k D : Type) [Field k] [CharP k 3] [Finite k] [Field D] [CharP D 3]
  [Algebra k D] [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
  [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
local notation "W" => constantModel D
local notation "A" => GeometricPoints (W)

theorem levelwiseGeometricKummer_iff_tate_zero :
    LevelwiseGeometricKummer k (E:=D) ↔ Subsingleton (tateModule 2 (absoluteSha k (W))) := by
  refine ⟨subsingleton_constantSha_tate_of_geometric_Kummer k,?_⟩
  intro vanish z sol
  let d := geometricCoboundary (W)
  let q := QuotientAddGroup.mk' d.range
  have localMem (n : ℕ) : q (z.val n) ∈ absoluteSha k (W) := by
    apply AddSubgroup.mem_iInf.mpr
    intro w
    change (QuotientAddGroup.mk' (geometricCoboundary ((W).map (completionInclusion w))).range
      ((fieldLocalisation (W) (completionInclusion w)).cocycles (z.val n))) = 0
    exact (QuotientAddGroup.eq_zero_iff _).2 (sol w n)
  let t : tateModule 2 (absoluteSha k (W)) :=
    ⟨fun n => ⟨q (z.val n),localMem n⟩,
      fun n => Subtype.ext ((q.map_zsmul _ _).symm.trans
        ((congrArg q (tateModule.pow_zsmul_coe z n)).trans q.map_zero)),
      fun n => Subtype.ext ((q.map_zsmul _ _).symm.trans (congrArg q (tateModule.zsmul_coe_succ z n)))⟩
  have lev := (constantSha_zero_iff_levelwise_geometric_Kummer k t z (fun _ => rfl)).1 (vanish.elim t 0)
  refine ⟨1,one_ne_zero,fun n => ?_⟩
  obtain ⟨P,rat,real⟩ := lev n
  exact ⟨P,rat,fun h => (one_zsmul _).trans (real h)⟩

omit [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)] in
theorem geometricKummerOnField_of_constantTateZero
    (zero : Subsingleton (tateModule 2 (absoluteSha k (W)))) : geometricKummerOnField k D := by
  let : Algebra k (SeparableClosure D) :=
    ((algebraMap D (SeparableClosure D)).comp (algebraMap k D)).toAlgebra
  let : IsScalarTower k D (SeparableClosure D) := IsScalarTower.of_algebraMap_eq' rfl
  exact (levelwiseGeometricKummer_iff_tate_zero k D).2 zero

end
end Fpt.MilneConstant.ShaTate
