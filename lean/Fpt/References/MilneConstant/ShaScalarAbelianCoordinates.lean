import Fpt.References.MilneConstant.ScalarAbelianArithmetic
import Fpt.References.MilneConstant.ShaFrobeniusEigenkernel

/-! Arithmetic Sha towers in characteristic three give Tate maps to a
single explicitly determined scalar-Frobenius abelian subvariety of the
Jacobian. Its closed embedding recovers the original Picard coordinates. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.MonObj AlgebraicGeometry AlgebraicGeometry.Scheme AddCommGroup
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField TateGraph
noncomputable section
attribute [local instance] Classical.decEq
set_option quotPrecheck false
variable (k D : Type) [Field k] [CharP k 3] [Finite k] [Field D] [CharP D 3]
    [Algebra k D] [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
    [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
local notation "κ" => separableClosure k (SeparableClosure D)
local notation "c₀" => algebraicClosure k D
local notation "M₀" => arithmeticFullConstantModel k D
local notation "M" => geometricCurveModel k D
local notation "W" => constantModel (κ)
local notation "A" => GeometricPoints (constantModel D)
attribute [local instance] arithmeticWeilScalar arithmeticWeilClosed arithmeticWeilChar arithmeticWeilElliptic
  arithmeticWeilDecider arithmeticWeilBase arithmeticWeilAlgebra arithmeticWeilTwo arithmeticWeilPower
  arithmeticWeilFunction arithmeticWeilClosure arithmeticWeilTower
attribute [local instance] geometricModelOver geometricModelIsCurve geometricModelSmooth geometricModelProper geometricModelNoetherian
local instance : Finite (c₀) := finite_fullConstants k D
local notation "r" => ellipticFrobeniusScalar (c₀)

private theorem detect_factor {R V Y Z : Type*} [Semiring R]
    [AddCommMonoid V] [AddCommMonoid Y] [AddCommMonoid Z]
    [Module R V] [Module R Y] [Module R Z] {P : Prop}
    {L : V →ₗ[R] Z} {U : V →ₗ[R] Y} {j : Y →ₗ[R] Z}
    (h : j.comp U = L) (detect : L = 0 → P) : U = 0 → P := by
  rintro rfl
  exact detect (h.symm.trans (LinearMap.comp_zero _))

set_option maxHeartbeats 1300000 in
/-- The factor, the embedding into the Jacobian, and its Frobenius scalar
are independent of the arithmetic Tate–Shafarevich class. -/
theorem constantSha_scalar_abelian_coordinates :
    ∃ (J : Over (Spec (.of (c₀)))) (_ : CommGrpObj J) (_ : IsAbelianVariety J)
      (rep : (picardFunctorDegree (M₀).toBase 0).obj.RepresentableBy J)
      (e : picardZero (κ) (M).C ≃* (GPoint (k:=(c₀)) (K:=(κ)) ⟶ J)),
      IsPicardZeroMul _ rep ∧
      ∀ t : tateModule 2 (absoluteSha k (constantModel D)),
      ∃ (z : tateModule 2 (cocycles (Galois D) A))
        (ζ : (n : ℕ) → rootsOfUnity (2^n) (κ))
        (prim : ∀ n, IsPrimitiveRoot (ζ n : (κ)ˣ) (2^n))
        (H : (n : ℕ) → PicardCoordinates («κ»:=(κ)) (M).C (2^n)
          (geometricConstantMap k D ((ζ n : (κ)ˣ):κ))
          (modelScalar k D n (2^n) (z.1 n) (tateModule.pow_zsmul_coe z n)))
        (U : tateModule 2 (W).toAffine.Point →ₗ[ℤ_[2]] tateModule 2 (Gp (K:=(κ)) (scalarAbelianFactor J 2 r))),
        (∀ n, QuotientAddGroup.mk' (geometricCoboundary (constantModel D)).range (z.1 n) = (t.1 n).1) ∧
        (∀ n, (ζ (n+1):(κ)ˣ)^2 = (ζ n:(κ)ˣ)) ∧
        (∀ u n, (e.symm (((scalarAbelianTateInclusion J 2 r (U u)).1 n).toMul)).1 =
          ((H n).hom (geometricWeilCharacter k D n (ζ n) (prim n) (tateModule.coordTorsion u n))).1.toMul) ∧
        (U=0 → t=0) := by
  obtain ⟨J,gJ,rep,e,s,_,_,hp,hs,hi,hpic,power,_,produce⟩ := constantSha_weil_jacobian k D
  have : IsIntegral J.left := GeometricallyIntegral.isIntegral_of_subsingleton J.hom
  have : Smooth J.hom := SmoothOfRelativeDimension.smooth (Scheme.arithmeticGenus (c₀) (M₀).C) J.hom
  have : IsAbelianVariety J := {}
  refine ⟨J,gJ,inferInstance,rep,e,hpic,fun t => ?_⟩
  obtain ⟨z,ζ,prim,H,L,hz,hζ,coordinates,_,equivariance,detect⟩ := produce t
  obtain ⟨U,hU,_⟩ := lift_elliptic_tate_map (c₀) J (geometricConstantRestriction k D s) power L equivariance
  refine ⟨z,ζ,prim,H,U,hz,hζ,fun u n => ?_,
    detect_factor (R:=ℤ_[2]) (V:=tateModule 2 (W).toAffine.Point)
      (Y:=tateModule 2 (Gp (K:=(κ)) (scalarAbelianFactor J 2 r)))
      (Z:=tateModule 2 (Gp (K:=(κ)) J)) hU detect⟩
  exact (congrArg (fun y : tateModule 2 (Gp (K:=(κ)) J) => (e.symm (y.1 n).toMul).1)
    (DFunLike.congr_fun hU u)).trans (coordinates u n)

end
end Fpt.MilneConstant.ShaTate
