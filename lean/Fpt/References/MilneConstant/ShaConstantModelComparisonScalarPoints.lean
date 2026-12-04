import Fpt.References.MilneConstant.ShaConstantModelComparisonScalar
import Fpt.References.MilneConstant.FrobeniusGalois

/-! The same arithmetic Frobenius lift acts by a scalar on all geometric
constant elliptic points and on their integral Tate module. -/
namespace Fpt.MilneConstant.ShaTate
open Fpt.CharThree Fpt.EllipticGalois FunctionField WeierstrassCurve.Affine AddCommGroup
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
attribute [local instance] Classical.decEq

theorem constantCoefficientAction_of_even_power {K : Type} [Field K] [CharP K 3]
    (s : K →+* K) (d : ℕ) (power : ∀ a : K, s a = a^(3^(2*d))) (P : (constantModel K).toAffine.Point) :
    constantCoefficientAction s P = (-3:ℤ)^d • P := by
  cases P with
  | zero => exact (map_zero _).trans (zsmul_zero _).symm
  | some x y h =>
    obtain ⟨_,hs⟩ := constantCoefficientAction_some s h
    obtain ⟨_,hf⟩ := constantFrobenius_pow_some (2*d) h
    rw [hs, ← constantFrobenius_even, hf, Point.some.injEq]
    exact ⟨power x,power y⟩

variable (k D : Type) [Field k] [CharP k 3] [Finite k] [Field D] [Algebra k D]
  [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
  [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
local notation "S" => SeparableClosure D
local notation "κ" => separableClosure k S
local notation "c₀" => algebraicClosure k D
local instance scalarPointsFullConstants : Algebra (c₀) (κ) := fullConstantsAlgebra k D

set_option maxHeartbeats 1000000 in
/-- All four scalar assertions, for a single lift and integer. -/
theorem exists_geometric_scalar_cyclotomic_points :
    ∃ (s : Gal(S/D)) (r : ℤ), r ≠ 1 ∧
      (∀ n (P : GeometricPoints (constantModel D)), (2:ℤ)^n • P = 0 → s • P = r • P) ∧
      (∀ u : (κ)ˣ, Units.map (geometricConstantRestriction k D s).toRingHom.toMonoidHom u = u^(r*r)) ∧
      (∀ a : κ, geometricConstantRestriction k D s a = a^(Nat.card (c₀)^2)) ∧
      ∀ P : (constantModel (κ)).toAffine.Point,
        constantCoefficientAction (geometricConstantRestriction k D s).toRingHom P = r • P := by
  letI : CharP S 3 := charP_of_injective_algebraMap (algebraMap k S).injective 3
  letI : CharP (κ) 3 := charP_of_injective_algebraMap (algebraMap k (κ)).injective 3
  obtain ⟨s,d,hd,card,scalar,power⟩ := exists_geometric_scalar_power k D
  refine ⟨s,(-3:ℤ)^d,?_,scalar,?_,?_,?_⟩
  · intro eq
    have bad : (3:ℕ)^d = 1 := by simpa [Int.natAbs_pow] using congrArg Int.natAbs eq
    exact (Nat.ne_of_gt (one_lt_pow₀ (by decide : 1 < (3:ℕ)) (Nat.ne_of_gt hd))) bad
  · intro u
    have exp : (-3:ℤ)^d * (-3)^d = ((3^(2*d):ℕ):ℤ) := by
      push_cast
      rw [← mul_pow,pow_mul]
      norm_num
    rw [exp,zpow_natCast]
    exact Units.ext (power u.val)
  · intro a
    rw [card,← pow_mul,Nat.mul_comm d]
    exact power a
  · intro P
    have eqn := constantCoefficientAction_of_even_power (K := κ)
      (geometricConstantRestriction k D s).toRingHom d power P
    let act (dec : DecidableEq (κ)) := letI : DecidableEq (κ) := dec; (-3:ℤ)^d • P
    exact eqn.trans (congrArg act (Subsingleton.elim (Classical.decEq (κ))
      (fun a b : κ => a.instDecidableEq b)))

theorem tate_scalar_of_coefficient_points {K : Type} [Field K] (s : K →+* K) (r : ℤ)
    (scalar : ∀ P : (constantModel K).toAffine.Point, constantCoefficientAction s P = r • P)
    (t : tateModule 2 (constantModel K).toAffine.Point) :
    tateModule.map (constantCoefficientAction s) t = r • t := by
  apply Subtype.ext
  funext n
  exact scalar (t.1 n)

end
end Fpt.MilneConstant.ShaTate
