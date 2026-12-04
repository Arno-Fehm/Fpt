import Fpt.References.PoonenStoll.AngularComponent
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.InfinityPlace.Basic

/-! On regular units at the origin the leading coefficient agrees with the
residue. We compare the weighted normal form of an affine coordinate with
the norm formula for the valuation at infinity. -/

open WeierstrassCurve.Affine Polynomial Module
open scoped Polynomial.Bivariate nonZeroDivisors RatFunc

namespace Fpt.PoonenStoll.AngularComponent

noncomputable section
variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

private def weightPoly (z : W.CoordinateRing) : K[X] :=
  expand K 2 ((CoordinateRing.basis W).repr z 0) +
    expand K 2 ((CoordinateRing.basis W).repr z 1) * X^3

private theorem leading_weightPoly (z : W.CoordinateRing) :
    (weightPoly W z).leadingCoeff = coordLeading W z := rfl

private theorem weightPoly_add (v w : W.CoordinateRing) :
    weightPoly W (v + w) = weightPoly W v + weightPoly W w := by
  simp only [weightPoly, map_add, Finsupp.add_apply, add_mul]
  abel

private theorem weightPoly_basis (p q : K[X]) :
    weightPoly W (p • 1 + q • CoordinateRing.mk W Y) = expand K 2 p + expand K 2 q * X^3 := by
  have e : p • 1 + q • CoordinateRing.mk W Y =
      p • CoordinateRing.basis W 0 + q • CoordinateRing.basis W 1 := by simp
  rw [e]
  simp only [weightPoly, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
    Basis.repr_self_apply, smul_eq_mul]
  norm_num

private theorem degree_expand_two (p : K[X]) : (expand K 2 p).degree = 2 • p.degree := by
  by_cases hp : p = 0
  · simp [hp]
  rw [degree_eq_natDegree ((expand_ne_zero (R := K) (by decide : 0 < 2)).mpr hp),
    degree_eq_natDegree hp, natDegree_expand]
  simp [Nat.mul_two, two_mul]

private theorem degree_weightPoly (z : W.CoordinateRing) :
    (weightPoly W z).degree = (Algebra.norm K[X] z).degree := by
  obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq z
  rw [weightPoly_basis, CoordinateRing.degree_norm_smul_basis]
  by_cases hp : p = 0
  · simp [hp, degree_mul, degree_expand_two]
  by_cases hq : q = 0
  · simp [hq, degree_expand_two]
  have qne := (expand_ne_zero (R := K) (by decide : 0 < 2)).mpr hq
  have pne := (expand_ne_zero (R := K) (by decide : 0 < 2)).mpr hp
  have hne : (expand K 2 p).degree ≠ (expand K 2 q * (X : K[X])^3).degree := by
    rw [degree_eq_natDegree pne, degree_eq_natDegree (mul_ne_zero qne (pow_ne_zero _ X_ne_zero)),
      natDegree_mul qne (pow_ne_zero _ X_ne_zero), natDegree_X_pow, natDegree_expand, natDegree_expand]
    exact_mod_cast (show p.natDegree * 2 ≠ q.natDegree * 2 + 3 by omega)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [degree_add_eq_right_of_degree_lt h, degree_mul, degree_X_pow, degree_expand_two]
    rw [degree_mul, degree_X_pow, degree_expand_two, degree_expand_two] at h
    exact (max_eq_right h.le).symm
  · rw [degree_add_eq_left_of_degree_lt h, degree_expand_two]
    rw [degree_mul, degree_X_pow, degree_expand_two, degree_expand_two] at h
    exact (max_eq_left h.le).symm

private theorem infinityPlace_coord (z : W.CoordinateRing) (hz : z ≠ 0) :
    W.infinityPlace (algebraMap W.CoordinateRing W.FunctionField z) =
      WithZero.exp ((weightPoly W z).natDegree : ℤ) := by
  classical
  have hmap := (IsFractionRing.injective W.CoordinateRing W.FunctionField).ne hz
  have hn : Algebra.norm (RatFunc K) (algebraMap W.CoordinateRing W.FunctionField z) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr (by simpa using hmap)
  rw [infinityPlace_apply, RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation_of_nonzero K hn, intDegree_norm_algebraMap_coordinateRing]
  congr 2
  exact natDegree_eq_of_degree_eq (degree_weightPoly W z).symm

/-- In a sum of two coordinate functions of different orders, the term of
larger valuation supplies the angular component. -/
private theorem coordLeading_add_of_lt (z w : W.CoordinateRing)
    (h : W.infinityPlace (algebraMap W.CoordinateRing W.FunctionField z) <
      W.infinityPlace (algebraMap W.CoordinateRing W.FunctionField w)) :
    coordLeading W (z + w) = coordLeading W w := by
  by_cases hz : z = 0
  · simp [hz]
  have hw : w ≠ 0 := by rintro rfl; simpa using h
  have hzp : weightPoly W z ≠ 0 := fun e ↦ coordLeading_ne_zero W hz
    (by rw [← leading_weightPoly, e, leadingCoeff_zero])
  have hwp : weightPoly W w ≠ 0 := fun e ↦ coordLeading_ne_zero W hw
    (by rw [← leading_weightPoly, e, leadingCoeff_zero])
  rw [infinityPlace_coord W z hz, infinityPlace_coord W w hw, WithZero.exp_lt_exp] at h
  rw [← leading_weightPoly, ← leading_weightPoly, weightPoly_add]
  apply leadingCoeff_add_of_degree_lt
  rw [degree_eq_natDegree hzp, degree_eq_natDegree hwp]
  exact_mod_cast h

/-- If a rational function reduces to a nonzero constant at the origin, its
angular component is that constant. -/
theorem functionLeading_of_infinityPlace_sub_lt_one (f : W.FunctionField) {a : K} (ha : a ≠ 0)
    (hf : W.infinityPlace (f - algebraMap K W.FunctionField a) < 1) :
    functionLeading W f = a := by
  obtain ⟨n,d,hd⟩ := IsLocalization.exists_mk'_eq W.CoordinateRing⁰ f
  have hd0 : d.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.property
  let j := algebraMap W.CoordinateRing W.FunctionField
  have hj : j d.val ≠ 0 := (map_ne_zero_iff j (IsFractionRing.injective _ _)).mpr hd0
  have hrel : f * j d.val = j n := by
    rw [← hd]
    exact IsLocalization.mk'_spec _ _ _
  let v := n - algebraMap K W.CoordinateRing a * d.val
  let w := algebraMap K W.CoordinateRing a * d.val
  have hval : W.infinityPlace (j v) < W.infinityPlace (j w) := by
    have hpos : 0 < W.infinityPlace (j d.val) := (zero_lt_iff.mpr <| (Valuation.ne_zero_iff _).mpr hj)
    have e : j v = (f - algebraMap K W.FunctionField a) * j d.val := by
      rw [sub_mul, hrel]
      simp [v, j, ← IsScalarTower.algebraMap_apply]
    rw [e, map_mul]
    change _ < W.infinityPlace (j (algebraMap K W.CoordinateRing a * d.val))
    rw [map_mul, map_mul, ← IsScalarTower.algebraMap_apply]
    rw [Valuation.IsTrivialOn.eq_one a ha, one_mul]
    simpa using mul_lt_mul_of_pos_right hf hpos
  have hleading := coordLeading_add_of_lt W v w hval
  rw [show v + w = n from sub_add_cancel _ _, map_mul, coordLeading_scalar] at hleading
  have hh := congrArg (functionLeading W) hrel
  change functionLeading W (f * algebraMap _ _ d.val) = functionLeading W (algebraMap _ _ n) at hh
  rw [map_mul, functionLeading_coord, functionLeading_coord, hleading] at hh
  exact mul_right_cancel₀ (coordLeading_ne_zero W hd0) hh

end
end Fpt.PoonenStoll.AngularComponent
