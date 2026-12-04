import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring

/-! Recognizing a map of elliptic points in the function-field model of isogenies. -/
namespace Fpt.MilneConstant.TateGraph
open WeierstrassCurve WeierstrassCurve.Affine TauCeti
noncomputable section
universe u
variable {k : Type u} [Field k] [DecidableEq k]
    {E B : WeierstrassCurve.Affine k} [E.IsElliptic] [B.IsElliptic]

set_option maxHeartbeats 600000 in
/-- It suffices to check regularity of pullbacks at the named degree-one
places. This includes the origin, which gives the pointedness condition. -/
theorem exists_hom_of_point_places (q : E.Point →+ B.Point)
    (j : B.FunctionField →ₐ[k] E.FunctionField)
    (regular : ∀ (P : E.Point) (a : B.FunctionField),
      a ∈ (B.pointEquivDegreeOnePlace (q P)).val.integers →
      j a ∈ (E.pointEquivDegreeOnePlace P).val.integers) :
    ∃ f : Isogeny.Hom E B, f.pointMapHom = q := by
  let := j.toAlgebra
  have : IsScalarTower k B.FunctionField E.FunctionField :=
    IsScalarTower.of_algebraMap_eq fun t => (j.commutes t).symm
  have : Algebra.IsIntegral B.FunctionField E.FunctionField :=
    (B.isFunctionField.isAlgebraic_of_isFunctionField E.isFunctionField).isIntegral
  have lies (P : E.Point) :
      ((E.pointEquivDegreeOnePlace P).val.valuation.comap j.toRingHom).IsEquiv
        (B.pointEquivDegreeOnePlace (q P)).val.valuation := by
    apply (Place.restrict_eq_iff_isEquiv_comap k B.FunctionField _ _).mp
    exact (Place.restrict_eq_iff_integers_le k B.FunctionField _ _).mpr (regular P)
  let φ : Isogeny E B := {
    pullback := j.comp (IsScalarTower.toAlgHom k B.CoordinateRing B.FunctionField)
    mapsInfinity := (CoordinatePullback.mapsInfinity_iff_isEquiv_comap_infinityPlace j).mpr (by
      have h := lies 0
      rw [q.map_zero] at h
      change ((E.pointEquivDegreeOnePlace Point.zero).val.valuation.comap j.toRingHom).IsEquiv
        (B.pointEquivDegreeOnePlace Point.zero).val.valuation at h
      simpa only [coe_pointEquivDegreeOnePlace_zero,Place.valuation_infinity] using h) }
  have hφ : j = φ.fieldPullback := Isogeny.fieldPullback_unique φ j fun _ => rfl
  refine ⟨Isogeny.Hom.ofIsogeny φ,AddMonoidHom.ext fun P => ?_⟩
  change (Isogeny.Hom.ofIsogeny φ).pointMap P = _
  apply (Isogeny.Hom.pointMap_ofIsogeny_eq_iff φ).mpr
  rw [← hφ]
  exact lies P

end
end Fpt.MilneConstant.TateGraph
