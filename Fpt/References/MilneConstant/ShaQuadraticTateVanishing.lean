import Fpt.References.MilneConstant.MixedTateQuadraticField
import Fpt.References.MilneConstant.MixedTateEllipticPoints
import Fpt.References.MilneConstant.ShaMixedTateVanishing
import Fpt.References.MilneConstant.ShaConstantModelComparisonScalarPoints

/-! The finite-field mixed Tate theorem, for the constant elliptic source
over the quadratic extension, yields the actual constant-curve vanishing. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.MonObj AlgebraicGeometry AlgebraicGeometry.Scheme AddCommGroup
open Fpt.CharThree Fpt.EllipticGalois FunctionField ShaExt TateGraph
noncomputable section
set_option quotPrecheck false
attribute [local instance] Classical.decEq

variable (k D : Type) [Field k] [CharP k 3] [Finite k] [Field D] [CharP D 3]
    [Algebra k D] [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
    [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]

local notation "κ" => ↥(separableClosure k (SeparableClosure D))
local notation "c₀" => ↥(algebraicClosure k D)

attribute [local instance] splitWeilAlgebra splitWeilScalar splitWeilClosed splitWeilChar
  splitWeilElliptic splitWeilDecider splitWeilBase
  geometricModelOver geometricModelSmooth geometricModelProper
local instance quadraticFullConstantsFinite : Finite (c₀) := finite_fullConstants k D
local instance quadraticFullConstantsChar : CharP (c₀) 3 :=
  charP_of_injective_algebraMap (algebraMap k (c₀)).injective 3
local instance quadraticFullConstantsClosure : IsAlgClosure (c₀) (κ) := fullConstants_isAlgClosure k D
local instance quadraticFullConstantsSepClosure : IsSepClosure (c₀) (κ) :=
  IsSepClosure.of_isAlgClosure_of_perfectField (c₀) (κ)

local notation "c₂" => QuadraticConstantField (c₀)
local notation "Eₗ" => Over.mk (constantModel (c₂)).projModelOver
local instance quadraticClosureAlgebra : Algebra (c₂) (κ) :=
  quadraticConstantFieldAlgebra (c₀) (κ)
local instance quadraticClosureTower : IsScalarTower (c₀) (c₂) (κ) :=
  quadraticConstantFieldTower (c₀) (κ)
local instance quadraticClosureSep : IsSepClosure (c₂) (κ) :=
  quadraticConstantFieldSepClosure (c₀) (κ)
local instance quadraticEllipticCurve : (constantModel (c₂)).IsElliptic :=
  shortModel_elliptic one_ne_zero
local instance quadraticEllipticAbelianVariety : IsAbelianVariety (Eₗ) :=
  constantProjectiveIsAbelian

set_option maxHeartbeats 1500000 in
/-- The only comparison required here is rational mixed Tate surjectivity
from the constant elliptic curve over the quadratic finite field. -/
theorem constantSha_of_quadratic_rational_mixed_span
    (mixed : ∀ (B : Over (Spec (.of (c₂)))) [GrpObj B] [IsAbelianVariety B],
      RationalMixedSpan (K := (κ)) (Eₗ) B) :
    Subsingleton (tateModule 2 (absoluteSha k (constantModel D))) := by
  obtain ⟨s, r, _, scalar, cyclo, power, pointScalar⟩ :=
    exists_geometric_scalar_cyclotomic_points k D
  obtain ⟨J, gJ, rep, hp, hs, hi, _, e, normalization, action⟩ :=
    exists_arithmeticJacobian_normalized k D
  let : CommGrpObj J := gJ
  have : IsProper J.hom := hp
  have : Smooth J.hom := by
    let := hs
    exact SmoothOfRelativeDimension.smooth
      (Scheme.arithmeticGenus (c₀) (arithmeticFullConstantModel k D).C) J.hom
  have : GeometricallyIntegral J.hom := hi
  have : IsAbelianVariety J := (isAbelianVariety_iff_geometricallyConnected J).mpr
    ⟨inferInstance, inferInstance, inferInstance⟩
  let Frob := quadraticConstantFieldFrobenius (c₀) (κ)
  have frob : Frob.restrictScalars (c₀) = geometricConstantRestriction k D s := by
    apply AlgEquiv.ext
    intro x
    exact (quadraticConstantField_frobenius_apply (c₀) (κ) x).trans (power x).symm
  let source := constantProjectiveGeoPoints (l := (c₂)) (K := (κ))
  have sourceScalar (P : (constantModel (κ)).toAffine.Point) :
      pointAction (Eₗ) Frob (source P) = r • source P := by
    have same : Frob.toRingHom = (geometricConstantRestriction k D s).toRingHom :=
      congrArg (fun σ : (κ) ≃ₐ[c₀] (κ) => σ.toRingHom) frob
    let zsmulWith (dec : DecidableEq (κ)) :=
      letI := dec
      r • P
    have scalarHere : constantCoefficientAction
        (geometricConstantRestriction k D s).toRingHom P = r • P :=
      (pointScalar P).trans (congrArg zsmulWith (Subsingleton.elim
        (fun a b : (κ) => a.instDecidableEq b) (splitWeilDecider k D)))
    calc
      _ = source (constantCoefficientAction Frob.toRingHom P) :=
        constantProjectiveGeoPoints_action Frob P
      _ = source (r • P) :=
        (congrArg (fun σ : (κ) →+* (κ) => source (constantCoefficientAction σ P)) same).trans
          (congrArg source scalarHere)
      _ = r • source P := map_zsmul source r P
  have rankTwo [d : DecidableEq (κ)] :
      Nonempty (tateModule 2 (constantModel (κ)).toAffine.Point ≃ₗ[ℤ_[2]] (Fin 2 → ℤ_[2])) := by
    have eq : d = Classical.decEq (κ) := Subsingleton.elim _ _
    subst d
    exact Supersingular.rank_two (K := (κ))
  obtain ⟨rank⟩ := rankTwo
  let basis := (Pi.basisFun ℤ_[2] (Fin 2)).map rank.symm
  exact constantSha_of_rational_mixed_span k D (l := (c₂)) basis s r scalar cyclo normalization
    (action _) frob source constantProjectiveSourceMap
    (constantProjectiveGeoPoints_left (l := (c₂))) sourceScalar (mixed _)

end
end Fpt.MilneConstant.ShaTate
