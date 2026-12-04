import Fpt.References.MilneConstant.MixedTatePointMapRealization
import Fpt.References.MilneConstant.ShaRealizedArithmeticVanishing

/-! Mixed Tate realization over the quadratic field gives the actual
elliptic point maps required by the arithmetic vanishing criterion. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj
open AlgebraicGeometry AlgebraicGeometry.Scheme AddCommGroup
open Fpt.CharThree Fpt.EllipticGalois FunctionField ShaExt TateGraph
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
local notation "T₂" => tateModule 2
local notation "R" => ℤ_[2]
local notation "u" => Spec.map (CommRingCat.ofHom (algebraMap (c₀) (κ)))
local notation "X" => Over.mk (W).projModelOver

attribute [local instance] splitWeilAlgebra splitWeilScalar splitWeilClosed splitWeilChar
  splitWeilElliptic splitWeilDecider splitWeilBase
  geometricModelOver geometricModelSmooth geometricModelProper
local instance mixedTateArithmeticBaseSmooth :
    SmoothOfRelativeDimension 1 ((M₀).C ↘ Spec (.of (c₀))) := (M₀).smooth
local instance mixedTateArithmeticBaseProper :
    IsProper ((M₀).C ↘ Spec (.of (c₀))) := (M₀).isProper

variable {l : Type} [Field l] [Fintype l] [CharP l 3] [Algebra (algebraicClosure k D) l]
  [Algebra l (separableClosure k (SeparableClosure D))]
  [IsScalarTower (algebraicClosure k D) l (separableClosure k (SeparableClosure D))]
  [IsSepClosure l (separableClosure k (SeparableClosure D))]

local notation "a" => Spec.map (CommRingCat.ofHom (algebraMap (c₀) l))
local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap l (κ)))

private def mixedTateEllipticSection (P : E) :
    Over.mk (𝟙 (Spec (.of (κ)))) ⟶ X :=
  Over.homMk ((W).projModelPointsEquiv.symm P).val ((W).projModelPointsEquiv.symm P).property

set_option maxHeartbeats 250000 in
/-- The Tate comparison over the enlarged constants applies to precisely
the normalized arithmetic Jacobian in the vanishing criterion. The source
comparison describes projective elliptic points and their coefficient action. -/
theorem constantSha_of_rational_mixed_span
    (basis : Module.Basis (Fin 2) R (T₂ (E))) (s : Galois D) (r : ℤ)
    (scalar : ∀ n (P : A), (2:ℤ)^n • P = 0 → s • P = r • P)
    (cyclo : ∀ z : (κ)ˣ, Units.map (geometricConstantRestriction k D s).toRingHom.toMonoidHom z =
      z^(r*r))
    {J : Over (Spec (.of (c₀)))} [CommGrpObj J] [IsAbelianVariety J]
    {rep : (picardFunctorDegree (M₀).toBase 0).obj.RepresentableBy J}
    {e : picardZero (κ) (M).C ≃* (Over.mk (u) ⟶ J)}
    (N : DescendedJacobianNormalization (k := (c₀)) (K := (κ))
      (geometricModelProjection k D) (geometricModel_isPullback k D) rep e)
    (action : ∀ (x : T₂ (G)) n,
      ((geometricPicardTateEquiv (M).C e
        (tateModule.map (Pic.mapHom (geometricModelAction k D
          (geometricConstantRestriction k D s)).hom).toAdditive x)).val n).toMul =
      specAlgEquivOver (geometricConstantRestriction k D s) ≫
        ((geometricPicardTateEquiv (M).C e x).val n).toMul)
    (frob : (FiniteField.frobeniusAlgEquivOfAlgebraic l (κ)).restrictScalars (c₀) =
      geometricConstantRestriction k D s)
    {Eₗ : Over (Spec (.of l))} [GrpObj Eₗ] [IsAbelianVariety Eₗ]
    (source : E ≃+ Gp (K := (κ)) Eₗ)
    (sourceMap : (Over.map (b)).obj (X) ⟶ Eₗ)
    (sourceEvaluation : ∀ P : E, (source P).toMul.left =
      ((W).projModelPointsEquiv.symm P).val ≫ sourceMap.left)
    (sourceScalar : ∀ P : E,
      pointAction Eₗ (FiniteField.frobeniusAlgEquivOfAlgebraic l (κ)) (source P) = r • source P)
    (mixed : RationalMixedSpan (K := (κ)) Eₗ ((Over.pullback (a)).obj J)) :
    Subsingleton (T₂ (absoluteSha k (constantModel D))) := by
  refine constantSha_of_realized_arithmetic_eigenvectors k D basis s r scalar cyclo N action ?_
  intro y eig
  have heig (j : ℕ) : pointAction J
      ((FiniteField.frobeniusAlgEquivOfAlgebraic l (κ)).restrictScalars (c₀)) (y.val j) = r • y.val j := by
    rw [frob]
    exact congrArg Additive.ofMul (eig j)
  obtain ⟨d, m, f, φ, c, hd, points, combination⟩ :=
    mixedTateArithmeticPointMaps basis r (mixedTateEllipticSection k D) source sourceMap
      sourceEvaluation sourceScalar mixed y heig
  refine ⟨d, m, f, φ, c, hd, fun i P => Over.OverMorphism.ext (points i P), combination⟩

end
end Fpt.MilneConstant.ShaTate
