import Fpt.References.PoonenStoll.OriginFunctionField
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place

/-! The Fpt translation agrees with the translation on places. Consequently
the translate of an affine coordinate-ring element reduces at the origin to
its ordinary value at the chosen point. -/

open WeierstrassCurve WeierstrassCurve.Affine TauCeti
open scoped WeierstrassCurve.Affine

namespace Fpt.PoonenStoll.EllipticFunction

noncomputable section
attribute [local instance] Classical.decEq
variable {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

private theorem genericPoint_eq_tau : genericPoint W = WeierstrassCurve.Affine.genericPoint W.toAffine := by
  rw [WeierstrassCurve.Affine.genericPoint_eq_some]
  rfl

/-- The two constructions pull back along the same translate of the generic point. -/
theorem translateFunction_eq_translation (P : (W.toAffine⁄K).Point) :
    translateFunction W P = (translation W.toAffine P).toAlgHom := by
  apply hom_ext_genericPoint
  rw [translateFunction_genericPoint, genericPoint_eq_tau, map_translation_genericPoint]
  rfl

/-- At infinity the translate of a rational function has the valuation it
had at the translating point. -/
theorem infinityPlace_translate_at_point (P : W.toAffine.Point) (f : W.toAffine.FunctionField) :
    W.toAffine.infinityPlace (translateFunction W (Point.equivBaseChangeSelf _ P) f) =
      (pointEquivDegreeOnePlace W.toAffine P).val.valuation f := by
  let t := translation W.toAffine (Point.equivBaseChangeSelf _ P)
  have hp : t⁻¹ • Place.infinity W.toAffine = (pointEquivDegreeOnePlace W.toAffine P).val := by
    rw [show t⁻¹ = translation W.toAffine (Point.equivBaseChangeSelf _ (-P)) by
      rw [map_neg, translation_neg]]
    rw [← coe_pointEquivDegreeOnePlace_zero, ← Point.zero_def, translation_smul_pointEquivDegreeOnePlace,
      zero_sub, neg_neg]
  have hh := congrArg (fun v : Place K W.toAffine.FunctionField ↦ v.valuation f) hp
  rw [translateFunction_eq_translation]
  simp only [Place.valuation_smul, AlgEquiv.aut_inv, AlgEquiv.symm_symm,
    Place.valuation_infinity] at hh
  exact hh

/-- The translate of an affine function, minus its value at the translating
point, vanishes at the origin. -/
theorem infinityPlace_translate_sub_evaluation {r s : K} (h : W.toAffine.Nonsingular r s)
    (z : W.toAffine.CoordinateRing) :
    let P := Point.equivBaseChangeSelf _ (.some r s h)
    let a := CoordinateRing.evalAlgHom (W := W.toAffine) (x := r) (y := s)
      ((by simpa using h.1) : (W.toAffine⁄K).Equation r s) z
    W.toAffine.infinityPlace (translateFunction W P (algebraMap _ _ z) -
      algebraMap K W.toAffine.FunctionField a) < 1 := by
  intro P a
  have : IsDedekindDomain W.toAffine.CoordinateRing :=
    have := isIntegrallyClosed_coordinateRing W.toAffine
    W.toAffine.isDedekindDomain_coordinateRing_of_isIntegrallyClosed
  let ev := CoordinateRing.evalAlgHom (W := W.toAffine) (x := r) (y := s)
    ((by simpa using h.1) : (W.toAffine⁄K).Equation r s)
  let y := z - algebraMap K W.toAffine.CoordinateRing a
  have hy : translateFunction W P (algebraMap W.toAffine.CoordinateRing _ y) =
      translateFunction W P (algebraMap _ _ z) - algebraMap K _ a := by
    rw [show y = z - algebraMap K _ a from rfl, map_sub, map_sub,
      ← IsScalarTower.algebraMap_apply, AlgHom.commutes]
  rw [← hy, infinityPlace_translate_at_point, coe_pointEquivDegreeOnePlace_some,
    Place.valuation_ofPrime_algebraMap_lt_one_iff, CoordinateRing.pointPlace_asIdeal,
    CoordinateRing.mem_XYIdeal_iff_evalAlgHom_eq_zero ((by simpa using h.1) : (W.toAffine⁄K).Equation r s)]
  simp [y, a]

end
end Fpt.PoonenStoll.EllipticFunction
