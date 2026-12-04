import Fpt.References.MilneConstant.FrobeniusGalois
import Fpt.References.MilneConstant.SupersingularGroundField
import Fpt.References.MilneConstant.ShaCurvePointGroup
import Fpt.References.MilneConstant.GeometricTateReduction

/-! Geometric points of the constant projective elliptic curve in the
finite-field Tate theorem use the same coefficient action as affine points. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.MonObj AlgebraicGeometry
open Fpt.CharThree Fpt.EllipticReduction TateGraph WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
set_option quotPrecheck false

variable {l K : Type} [Field l] [Field K] [DecidableEq K] [Algebra l K]
  [CharP l 3] [CharP K 3]
local notation "g" => algebraMap l K
local notation "W" => constantModel l
local notation "Wₖ" => constantModel K
local notation "Eₗ" => Over.mk (W).projModelOver
local notation "u" => Spec.map (CommRingCat.ofHom (g))

local instance mixedEllipticSource : (W).IsElliptic := shortModel_elliptic one_ne_zero
local instance mixedEllipticGeometric : (Wₖ).IsElliptic := shortModel_elliptic one_ne_zero

theorem constantProjectiveIsAbelian :
    IsAbelianVariety (Eₗ) :=
  (isAbelianVariety_iff_geometricallyConnected _).mpr
    ⟨inferInstanceAs (IsProper (W).projModelOver), inferInstanceAs (Smooth (W).projModelOver),
      inferInstanceAs (GeometricallyConnected (W).projModelOver)⟩

private def sourcePointCongr {V V' : WeierstrassCurve K} (h : V = V') :
    V.toAffine.Point ≃+ V'.toAffine.Point := by
  subst V'
  exact AddEquiv.refl _

omit [CharP K 3] in
private theorem sourcePointCongr_some {V V' : WeierstrassCurve K} (h : V = V') {x y : K}
    (p : V.toAffine.Nonsingular x y) :
    sourcePointCongr h (.some x y p) = .some x y (h ▸ p) := by
  subst V'
  rfl

private def projectiveSourceProjection (V : WeierstrassCurve K) (h : V = (W).map (g)) :
    (Over.map (u)).obj (Over.mk V.projModelOver) ⟶ Eₗ := by
  subst V
  exact Over.homMk ((W).projModelBaseChange (g)) ((W).projModelBaseChange_projModelOver (g))

/-- The projective model of the constant equation over the closure maps to
that same equation over its finite ground field. -/
def constantProjectiveSourceMap :
    (Over.map (u)).obj (Over.mk (Wₖ).projModelOver) ⟶ Eₗ :=
  projectiveSourceProjection (Wₖ) (Supersingular.base_eq (g)).symm

/-- Affine group coordinates and projective geometric points over the
ground field are the same group. -/
def constantProjectiveGeoPoints :
    (Wₖ).toAffine.Point ≃+ Additive (Over.mk (u) ⟶ Eₗ) :=
  (sourcePointCongr (Supersingular.base_eq (g)).symm).trans (fieldPointSectionAddEquiv (W))

set_option maxHeartbeats 1000000 in
theorem constantProjectiveGeoPoints_left (P : (Wₖ).toAffine.Point) :
    ((constantProjectiveGeoPoints (l := l) P).toMul).left =
      ((Wₖ).projModelPointsEquiv.symm P).val ≫ (constantProjectiveSourceMap (l := l) (K := K)).left := by
  change fieldPointSection (W) (sourcePointCongr (Supersingular.base_eq (g)).symm P) = _
  have h (V : WeierstrassCurve K) [V.IsElliptic]
      (q : V = (W).map (g)) (p : V.toAffine.Point) :
      fieldPointSection (W) (sourcePointCongr q p) =
        (V.projModelPointsEquiv.symm p).val ≫ (projectiveSourceProjection V q).left := by
    subst V
    rfl
  exact h (Wₖ) (Supersingular.base_eq (g)).symm P

set_option maxHeartbeats 800000 in
/-- Precomposition acts on affine coordinates even for an inseparable field endomorphism. -/
theorem constantProjectiveGeoPoints_precomp (σ : K →ₐ[l] K) (P : (Wₖ).toAffine.Point) :
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
        ((constantProjectiveGeoPoints (l := l) P).toMul).left =
      ((constantProjectiveGeoPoints (l := l) (constantCoefficientAction σ.toRingHom P)).toMul).left := by
  have comp : σ.toRingHom.comp (g) = (g) := RingHom.ext σ.commutes
  cases P with
  | zero =>
    have h : constantCoefficientAction σ.toRingHom Point.zero = Point.zero := by
      let : DecidableEq K := Classical.decEq K
      exact map_zero (constantCoefficientAction σ.toRingHom)
    rw [h]
    change _ ≫ ((constantProjectiveGeoPoints (l := l) 0).toMul).left =
      ((constantProjectiveGeoPoints (l := l) 0).toMul).left
    rw [map_zero]
    let b : Over.mk (u) ⟶ Over.mk (u) := Over.homMk
      (Spec.map (CommRingCat.ofHom σ.toRingHom)) (by
        change Spec.map _ ≫ Spec.map _ = Spec.map _
        rw [← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext comp))
    exact congrArg (fun z : Over.mk (u) ⟶ Eₗ => z.left)
      (show b ≫ (1 : Over.mk (u) ⟶ Eₗ) = 1 by simp)
  | some x y h =>
    obtain ⟨h', he⟩ := constantCoefficientAction_some σ.toRingHom h
    rw [he]
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
        fieldPointSection (W) (sourcePointCongr (Supersingular.base_eq (g)).symm (.some x y h)) =
      fieldPointSection (W) (sourcePointCongr (Supersingular.base_eq (g)).symm
        (.some (σ.toRingHom x) (σ.toRingHom y) h'))
    unfold fieldPointSection
    rw [sourcePointCongr_some, sourcePointCongr_some]
    rw [projModelPointsEquiv_symm_some_projModelBaseChange,
      projModelPointsEquiv_symm_some_projModelBaseChange, SpecMap_projModelPoint]
    apply projModelPoint_eq_projModelPoint_iff.mpr
    refine ⟨comp, 1, ?_⟩
    funext j
    fin_cases j <;> simp

variable [IsAlgClosed K] [IsSepClosure l K]
local instance mixedEllipticSourceAV : IsAbelianVariety (Eₗ) := constantProjectiveIsAbelian

/-- The coordinate comparison intertwines the arithmetic Galois action. -/
theorem constantProjectiveGeoPoints_action (σ : K ≃ₐ[l] K) (P : (Wₖ).toAffine.Point) :
    pointAction (Eₗ) σ (constantProjectiveGeoPoints (l := l) P) =
      constantProjectiveGeoPoints (l := l) (constantCoefficientAction σ.toRingHom P) := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  exact constantProjectiveGeoPoints_precomp σ.toAlgHom P

end
end Fpt.MilneConstant.ShaTate
