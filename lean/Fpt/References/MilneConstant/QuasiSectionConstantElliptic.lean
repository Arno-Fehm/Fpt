import Fpt.References.MilneConstant.QuasiSectionGenericTransfer
import Fpt.References.MilneConstant.QuasiSectionCurveExtension
import Fpt.References.MilneConstant.MixedTateEllipticPoints
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Integral
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Smooth

/-! A surjective homomorphism onto the fixed supersingular elliptic curve
admits a homomorphism back whose composite is a nonzero integer multiple. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.MonObj AlgebraicGeometry
open Fpt.CharThree Fpt.EllipticReduction ShaTate WeierstrassCurve.Affine
noncomputable section
set_option quotPrecheck false
variable {k F : Type} [Field k] [CharP k 3] [Field F] [Algebra k F]
local notation "E₀" => Over.mk (constantModel k).projModelOver
local instance : (constantModel k).IsElliptic := shortModel_elliptic one_ne_zero

private theorem scalar_frobenius_field_point [CharP F 3] (m : ℕ) (χ : F →ₐ[k] F)
    (power : ∀ a, χ a = a ^ 3^(2*m)) (p : GPoint (k := k) (K := F) ⟶ E₀) :
    fieldPointPullback χ ≫ p = p ^ ((-3 : ℤ)^m) := by
  classical
  obtain ⟨P,hP⟩ := (constantProjectiveGeoPoints (l := k) (K := F)).surjective (Additive.ofMul p)
  have h : constantCoefficientAction χ.toRingHom P = (-3 : ℤ)^m • P := by
    rw [← constantFrobenius_even]
    cases P with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | some x y h =>
      obtain ⟨_, e⟩ := constantCoefficientAction_some χ.toRingHom h
      obtain ⟨_, e'⟩ := constantFrobenius_pow_some (2*m) h
      rw [e, e', Point.some.injEq]
      exact ⟨power x,power y⟩
  have e := constantProjectiveGeoPoints_precomp χ P
  rw [h, map_zsmul, hP] at e
  apply Over.OverMorphism.ext
  exact e

local instance : IsAbelianVariety E₀ := constantProjectiveIsAbelian

/-- Trace a lift of the generic point, remove the inseparable part by an
even Frobenius, and extend the resulting point over the projective curve. -/
theorem exists_quasiSection_constant_elliptic [Fintype k] [Algebra (ZMod 3) k]
    (Z : Over (Spec (.of k))) [GrpObj Z] [IsAbelianVariety Z]
    (f : Z ⟶ E₀) [IsMonHom f] [Surjective f.left] [LocallyOfFiniteType f.left] :
    ∃ (c : ℤ) (h : E₀ ⟶ Z), c ≠ 0 ∧ IsMonHom h ∧ h ≫ f = (𝟙 E₀)^c := by
  classical
  have : IsIntegral (E₀).left := inferInstanceAs (IsIntegral (constantModel k).projModel)
  have : SmoothOfRelativeDimension 1 (E₀).hom :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (constantModel k).projModelOver)
  let F := (E₀).left.functionField
  let B := ConstantMaps.generic E₀
  let : Algebra k F := (Spec.preimage B.hom).hom.toAlgebra
  have : CharP F 3 := charP_of_injective_algebraMap (algebraMap k F).injective 3
  have eb : GPoint (k := k) (K := F) = B := by
    apply congrArg Over.mk
    exact Spec.map_preimage B.hom
  let i := eqToIso eb
  let p := i.hom ≫ ConstantMaps.genericPoint E₀
  obtain ⟨m,d,χ,b,hd,power,hb⟩ := finite_multiple_of_even_frobenius_lifts Z E₀ f p
  rw [scalar_frobenius_field_point m χ power, ← zpow_natCast, ← zpow_mul] at hb
  let c := (-3 : ℤ)^m * (d : ℤ)
  have : IsMonHom ((𝟙 E₀)^c) := by
    apply isMonHom_of_pointed
    rw [GrpObj.comp_zpow, Category.comp_id]
    change (1 : _ ⟶ E₀)^c = 1
    exact one_zpow c
  obtain ⟨h,hh,eq⟩ := group_lift_of_generic_curve_lift f ((𝟙 E₀)^c) (i.inv ≫ b) (by
    rw [Category.assoc,hb]
    change i.inv ≫ (i.hom ≫ ConstantMaps.genericPoint E₀)^c = _
    rw [GrpObj.comp_zpow, Iso.inv_hom_id_assoc, GrpObj.comp_zpow, Category.comp_id])
  exact ⟨c,h,mul_ne_zero (pow_ne_zero _ (by decide)) (Int.natCast_ne_zero.mpr hd.ne'),hh,eq⟩

end
end Fpt.MilneConstant.TateGraph
