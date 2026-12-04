import Fpt.References.MilneConstant.ShaArithmeticJacobianSliceSpan
import Fpt.References.MilneConstant.ShaPicardEigenvectors

/-! Arithmetic realizations of individual Frobenius eigenvectors, after
clearing denominators, give the geometric pullbacks needed for vanishing. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.MonObj AlgebraicGeometry AlgebraicGeometry.Scheme AddCommGroup
open Fpt.CharThree Fpt.EllipticGalois FunctionField ShaExt
noncomputable section
set_option quotPrecheck false
attribute [local instance] Classical.decEq

variable (k D : Type) [Field k] [CharP k 3] [Finite k] [Field D] [CharP D 3]
    [Algebra k D] [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
    [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]

local notation "κ" => separableClosure k (SeparableClosure D)
local notation "c₀" => algebraicClosure k D
local notation "M" => geometricCurveModel k D
local notation "M₀" => arithmeticFullConstantModel k D
local notation "W" => constantModel (κ)
local notation "E" => (W).toAffine.Point
local notation "A" => GeometricPoints (constantModel D)
local notation "G" => Additive (M).C.Pic
local notation "T" => tateModule 2
local notation "R" => ℤ_[2]
local notation "u" => Spec.map (CommRingCat.ofHom (algebraMap (c₀) (κ)))

attribute [local instance] splitWeilAlgebra splitWeilScalar splitWeilClosed splitWeilChar
  splitWeilElliptic splitWeilDecider splitWeilBase
  geometricModelOver geometricModelSmooth geometricModelProper
local instance realizedArithmeticBaseSmooth : SmoothOfRelativeDimension 1 ((M₀).C ↘ Spec (.of (c₀))) :=
  (M₀).smooth
local instance realizedArithmeticBaseProper : IsProper ((M₀).C ↘ Spec (.of (c₀))) := (M₀).isProper

/-- To prove vanishing, it suffices to realize a nonzero natural multiple of
each arithmetic Frobenius eigenvector by evaluating a finite integral two-adic
linear combination of actual elliptic point maps on one basis vector. The
comparison and its normalization come from `exists_arithmeticJacobian_normalized`. -/
theorem constantSha_of_realized_arithmetic_eigenvectors
    (basis : Module.Basis (Fin 2) R (T (E))) (s : Galois D) (r : ℤ)
    (scalar : ∀ n (P : A), (2:ℤ)^n • P = 0 → s • P = r • P)
    (cyclo : ∀ z : (κ)ˣ, Units.map (geometricConstantRestriction k D s).toRingHom.toMonoidHom z =
      z^(r*r))
    {J : Over (Spec (.of (c₀)))} [CommGrpObj J]
    {rep : (picardFunctorDegree (M₀).toBase 0).obj.RepresentableBy J}
    {e : picardZero (κ) (M).C ≃* (Over.mk (u) ⟶ J)}
    (N : DescendedJacobianNormalization (k := (c₀)) (K := (κ))
      (geometricModelProjection k D) (geometricModel_isPullback k D) rep e)
    (action : ∀ (x : T (G)) n,
      ((geometricPicardTateEquiv (M).C e
        (tateModule.map (Pic.mapHom (geometricModelAction k D
          (geometricConstantRestriction k D s)).hom).toAdditive x)).val n).toMul =
      specAlgEquivOver (geometricConstantRestriction k D s) ≫
        ((geometricPicardTateEquiv (M).C e x).val n).toMul)
    (realize : ∀ y : T (Additive (Over.mk (u) ⟶ J)),
      (∀ n, specAlgEquivOver (geometricConstantRestriction k D s) ≫ (y.val n).toMul =
        (r • y.val n).toMul) →
      ∃ (d m : ℕ) (f : Fin m → ((Over.map (u)).obj (Over.mk (W).projModelOver) ⟶ J))
        (φ : Fin m → ((E) →+ Additive (Over.mk (u) ⟶ J))) (c : Fin m → R),
        d ≠ 0 ∧
        (∀ (i : Fin m) (P : (E)), (φ i P).toMul = descendedJacobianEvaluate
          (X := Over.mk (W).projModelOver) (f i)
          (Over.homMk ((W).projModelPointsEquiv.symm P).val
            ((W).projModelPointsEquiv.symm P).property)) ∧
        (∑ i, c i • tateModule.map (ℓ:=2) (φ i) (basis 0)) = (d:R) • y) :
    Subsingleton (T (absoluteSha k (constantModel D))) := by
  apply constantSha_of_picard_eigenvectors k D basis s r scalar cyclo
  intro x eig
  let eT := geometricPicardTateEquiv (M).C e
  let y := eT x
  have eigY (n : ℕ) : specAlgEquivOver (geometricConstantRestriction k D s) ≫ (y.val n).toMul =
      (r • y.val n).toMul := by
    have h := action x n
    rw [eig, map_zsmul] at h
    exact h.symm
  obtain ⟨d, m, f, φ, c, hd, realized, atBasis⟩ := realize y eigY
  let L (i : Fin m) := eT.symm.toLinearMap.comp (tateModule.map (ℓ:=2) (φ i))
  have mem (i : Fin m) : L i ∈ picardPullbackSpan (W) (projectiveWeierstrassModel (W)) (M).C :=
    arithmeticJacobian_constantCurve_tateMap_mem_pullbackSpan k D N (f i) (φ i) (realized i)
  have combined : (∑ i, c i • L i) ∈ picardPullbackSpan (W) (projectiveWeierstrassModel (W)) (M).C :=
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (mem i))
  refine ⟨d, ∑ i, c i • L i, combined, hd, ?_⟩
  calc
    _ = eT.symm (∑ i, c i • tateModule.map (ℓ:=2) (φ i) (basis 0)) := by
      simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, map_sum, map_smul]
    _ = eT.symm ((d:R) • y) := congrArg eT.symm atBasis
    _ = (d:R) • eT.symm y := map_smul eT.symm _ _
    _ = (d:R) • x := congrArg ((d:R) • ·) (eT.symm_apply_apply x)

end
end Fpt.MilneConstant.ShaTate
