import Fpt.References.PoonenStoll.OriginVerticalTangent
import Fpt.References.PoonenStoll.OriginLineClasses
import Fpt.References.PoonenStoll.OriginClassTranslation

/-! Compatibility of translation on the affine function field with the
principal divisor of the vertical line through the translating point,
in the non-two-torsion case. -/
namespace Fpt.PoonenStoll.EllipticFunction
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Fpt.CharThree Fpt.Kummer Divisor PrincipalDivisors
open scoped WeierstrassCurve.Affine
attribute [local instance] Classical.decEq
variable {K : Type} [Field K] [CharP K 3] {a b : K} [(shortModel a b).IsElliptic]
local notation "W" => shortModel a b
local notation "F" => Affine.FunctionField (shortModel a b)
local notation "i" => algebraMap K F
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem vertical_tangent_equivariant {G : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace (W).toAffine.Point] [IsTopologicalAddGroup (W).toAffine.Point]
    [DistribMulAction G (W).toAffine.Point] (z : cocycles G (W).toAffine.Point)
    {r s : K} (h : (W).toAffine.Nonsingular r s) (hs : s ≠ 0) :
    let T : (W).toAffine.Point := Point.some r s h
    functionOfPrincipalDivisor (W).toAffine z (pullbackPrincipal z T (verticalDivisor z T)) =
      translateClasses W T (functionOfPrincipalDivisor (W).toAffine z (verticalDivisor z T)) := by
  dsimp only
  have h2 : (2 : K) ≠ 0 := fun h => by have := (CharP.cast_eq_zero_iff K 3 2).mp h; omega
  have hv : ¬ (r = r ∧ s = (W).toAffine.negY r s) := by
    rintro ⟨_, he⟩
    have he' : s = -s := by simpa [shortModel, Affine.negY] using he
    exact (mul_ne_zero h2 hs) (by linear_combination he')
  rw [pullback_vertical_tangent, map_sub, functionOf_line _ z h h hv, map_add,
    functionOf_verticalDivisor _ z h]
  let l := line (W).toAffine (linePolynomial r s ((W).toAffine.slope r r s s))
  let v := vertical (W).toAffine r
  let π := QuotientGroup.mk' (Units.map (algebraMap K F).toMonoidHom).range
  change π l / (π v * π v) = π (translateUnits W (.some r s h) v)
  refine (congrArg (fun x => π l / x) (map_mul π v v).symm).trans ?_
  refine (map_div π l (v*v)).symm.trans ?_
  apply Eq.symm
  apply class_eq_of_constant_mul W _ _ (-(2*s)) (neg_ne_zero.mpr (mul_ne_zero h2 hs))
  rw [Units.val_div_eq_div_val, Units.val_mul]
  change translateFunction W (.some r s h) (vertical (W).toAffine r).val =
    i (-(2*s)) * (l.val / (v.val * v.val))
  simp only [l, v, vertical_val, div_eq_mul_inv, ← pow_two]
  rw [translate_vertical_tangent h hs]
  ring

end
end Fpt.PoonenStoll.EllipticFunction
