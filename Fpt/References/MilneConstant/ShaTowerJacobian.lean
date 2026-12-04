import Fpt.References.MilneConstant.ShaArithmeticJacobian
import Fpt.References.MilneConstant.ShaScalarPicardAction
import Fpt.References.MilneConstant.ShaTowerPicard
import Fpt.References.MilneConstant.ShaConstantModelComparisonScalarPoints

/-! Compatible Jacobian points associated to the arithmetic Tate–Shafarevich
group, with their geometric Kummer coordinates and Frobenius action. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open CategoryTheory CategoryTheory.MonObj AlgebraicGeometry AlgebraicGeometry.Scheme AddCommGroup
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField
attribute [local instance] Classical.decEq
set_option quotPrecheck false

variable (k D : Type) [Field k] [CharP k 3] [Finite k] [Field D] [CharP D 3]
  [Algebra k D] [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
  [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
local notation "S" => SeparableClosure D
local notation "κ" => separableClosure k S
local notation "c₀" => algebraicClosure k D
local notation "Δ" => geometricConstantExtension k D S
local instance towerJacobianAlgebra : Algebra (κ) (Δ) := constantAlgebra (K:=D) (κ)
local instance towerJacobianScalar : Algebra (c₀) (κ) := fullConstantsAlgebra k D
local instance towerJacobianClosed : IsAlgClosed (κ) := IsAlgClosure.isAlgClosed (R:=k) (K:=(κ))
local instance towerJacobianTwoNeZero : NeZero (2:(κ)) := ⟨by
  have : CharP (κ) 3 := charP_of_injective_algebraMap (algebraMap k (κ)).injective 3
  intro h
  have := (CharP.cast_eq_zero_iff (κ) 3 2).mp h
  omega⟩
local instance towerJacobianPowerNeZero (n : ℕ) : NeZero ((2^n:ℕ):(κ)) := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  infer_instance
attribute [local instance] geometricModelOver geometricModelIsCurve geometricModelSmooth geometricModelProper geometricModelNoetherian
local notation "M" => geometricCurveModel k D
local notation "M₀" => arithmeticFullConstantModel k D
local notation "A" => GeometricPoints (constantModel D)
local instance towerJacobianBase : (M₀).C.Over (Spec (.of (c₀))) := ⟨(M₀).toBase⟩

set_option maxHeartbeats 900000 in
/-- The Jacobian, Frobenius, and its elliptic eigenvalue are fixed independently
of the Tate–Shafarevich class. Each such class has an arithmetic cocycle lift
whose Picard monodromy is realized by a compatible family of geometric
Jacobian points in that eigenspace. -/
theorem constantSha_jacobian_eigenspace :
    ∃ (J : Over (Spec (.of (c₀)))) (_ : CommGrpObj J)
      (repJ : (picardFunctorDegree (M₀).toBase 0).obj.RepresentableBy J)
      (e : picardZero (κ) (M).C ≃*
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (c₀) (κ)))) ⟶ J))
      (s : Galois D) (r : ℤ), r ≠ 1 ∧ IsProper J.hom ∧
      SmoothOfRelativeDimension (Scheme.arithmeticGenus (c₀) (M₀).C) J.hom ∧
      GeometricallyIntegral J.hom ∧ IsPicardZeroMul _ repJ ∧
      (∀ n (x : A), (2:ℤ)^n • x = 0 → s • x = r • x) ∧
      (∀ a : κ, geometricConstantRestriction k D s a = a^(Nat.card (c₀)^2)) ∧
      (∀ x : (constantModel (κ)).toAffine.Point,
        constantCoefficientAction (geometricConstantRestriction k D s).toRingHom x = r • x) ∧
      ∀ t : tateModule 2 (absoluteSha k (constantModel D)),
      ∃ (z : tateModule 2 (cocycles (Galois D) A))
        (ζ : (n : ℕ) → rootsOfUnity (2^n) (κ))
        (H : (n : ℕ) → PicardCoordinates («κ» := (κ)) (M).C (2^n)
          (geometricConstantMap k D ((ζ n : (κ)ˣ):κ))
          (modelScalar k D n (2^n) (z.1 n) (tateModule.pow_zsmul_coe z n)))
        (P : dyadicDual A →+ tateModule 2 (Additive
          (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (c₀) (κ)))) ⟶ J))),
        (∀ n, QuotientAddGroup.mk' (geometricCoboundary (constantModel D)).range (z.1 n) = (t.1 n).1) ∧
        (∀ n, IsPrimitiveRoot (ζ n : (κ)ˣ) (2^n)) ∧
        (∀ n, (ζ (n+1) : (κ)ˣ)^2 = (ζ n : (κ)ˣ)) ∧
        (∀ u n, (e.symm ((P u).1 n).toMul).1 = ((H n).hom (u.1 n)).1.toMul) ∧
        ∀ u n, specAlgEquivOver (geometricConstantRestriction k D s) ≫ ((P u).1 n).toMul =
          (r • (P u).1 n).toMul := by
  obtain ⟨J,gJ,repJ,proper,smooth,integral,picard,e,action⟩ := exists_arithmeticJacobian k D
  obtain ⟨s,r,hr,scalar,cyclo,power,points⟩ := exists_geometric_scalar_cyclotomic_points k D
  refine ⟨J,gJ,repJ,e,s,r,hr,proper,smooth,integral,picard,scalar,power,points,fun t => ?_⟩
  obtain ⟨z,ζ,H,Q,rep,sol,prim,square,_,coord⟩ := constantSha_tower_picard_realization k D t
  let eT := ShaExt.geometricPicardTateEquiv (M).C e
  let P := eT.toLinearMap.toAddMonoidHom.comp Q
  refine ⟨z,ζ,H,P,rep,prim,square,?_,?_⟩
  · intro u n
    change (e.symm ((ShaExt.geometricPicardTateEquiv (M).C e (Q u)).1 n).toMul).1 = _
    rw [ShaExt.geometricPicardTateEquiv_coord, MulEquiv.symm_apply_apply]
    exact congrArg Additive.toMul (coord u n)
  · intro u n
    let σ := geometricConstantRestriction k D s
    let γ := geometricModelAction k D σ
    have eig : tateModule.map (Pic.mapHom γ.hom).toAdditive (Q u) = r • Q u := by
      apply Subtype.ext
      funext i
      change (Pic.mapHom γ.hom).toAdditive ((Q u).1 i) = r • (Q u).1 i
      rw [coord u i]
      exact modelPicard_scalar_frobenius k D i (2^i) s r (scalar i) cyclo (ζ i) (prim i)
        (z.1 i) (tateModule.pow_zsmul_coe z i) (fun w => sol w i) (H i) (u.1 i)
    have eq := action σ (Q u) n
    rw [eig, map_zsmul] at eq
    exact eq.symm

end
end Fpt.MilneConstant.ShaTate
