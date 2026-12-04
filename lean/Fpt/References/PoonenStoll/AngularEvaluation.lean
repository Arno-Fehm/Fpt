import Fpt.References.PoonenStoll.AngularEvaluationInfinity
import Fpt.References.PoonenStoll.AngularEvaluationPlace

/-! At a finite point at which a rational function has a nonzero affine
value, its translated angular component gives exactly that value. -/

open WeierstrassCurve WeierstrassCurve.Affine
open Fpt.PoonenStoll.EllipticFunction
open scoped WeierstrassCurve.Affine

namespace Fpt.PoonenStoll.AngularComponent

noncomputable section
attribute [local instance] Classical.decEq

variable {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

/-- At any rational point, a unit with residue (a) has translated angular
component (a). This form does not depend on a numerator or denominator. -/
theorem functionLeading_translate_of_residue (P : W.toAffine.Point) (f : W.toAffine.FunctionField)
    {a : K} (ha : a ≠ 0) (hres : (pointEquivDegreeOnePlace W.toAffine P).val.valuation
      (f - algebraMap K W.toAffine.FunctionField a) < 1) :
    functionLeading W.toAffine (translateFunction W (Point.equivBaseChangeSelf _ P) f) = a := by
  apply functionLeading_of_infinityPlace_sub_lt_one W.toAffine _ ha
  rw [← (translateFunction W _).commutes a, ← map_sub, infinityPlace_translate_at_point]
  exact hres

variable {r s : K} (h : W.toAffine.Nonsingular r s)

/-- Ordinary affine evaluation of a coordinate function at the translating point. -/
abbrev affineValue : W.toAffine.CoordinateRing →ₐ[K] K :=
  CoordinateRing.evalAlgHom (W := W.toAffine) (x := r) (y := s)
    ((by simpa using h.1) : (W.toAffine⁄K).Equation r s)

/-- A coordinate-ring element nonzero at (P) has angular component (f(P))
after pullback by (P). -/
theorem functionLeading_translate_coordinate (z : W.toAffine.CoordinateRing)
    (hz : affineValue W h z ≠ 0) :
    functionLeading W.toAffine (translateFunction W (Point.equivBaseChangeSelf _ (.some r s h))
      (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField z)) = affineValue W h z :=
  functionLeading_of_infinityPlace_sub_lt_one W.toAffine _ hz
    (infinityPlace_translate_sub_evaluation W h z)

/-- A presentation (z/w) in the function field evaluates by taking the
quotient of the ordinary affine values whenever both are nonzero. -/
theorem functionLeading_translate_fraction (z w : W.toAffine.CoordinateRing)
    (hz : affineValue W h z ≠ 0) (hw : affineValue W h w ≠ 0) :
    let j := algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
    functionLeading W.toAffine (translateFunction W (Point.equivBaseChangeSelf _ (.some r s h))
      (j z / j w)) = affineValue W h z / affineValue W h w := by
  intro j
  let t := translateFunction W (Point.equivBaseChangeSelf _ (.some r s h))
  have hw' : j w ≠ 0 :=
    (map_ne_zero_iff j (IsFractionRing.injective _ _)).mpr fun e ↦ hw (e ▸ map_zero _)
  have equal := congrArg (functionLeading W.toAffine) (congrArg t (div_mul_cancel₀ (j z) hw'))
  rw [map_mul, map_mul, functionLeading_translate_coordinate W h w hw,
    functionLeading_translate_coordinate W h z hz] at equal
  exact (eq_div_iff hw).mpr equal

end
end Fpt.PoonenStoll.AngularComponent
