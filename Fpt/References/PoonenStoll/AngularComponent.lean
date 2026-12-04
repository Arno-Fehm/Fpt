import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic

/-! The leading coefficient of a rational function at the origin of a
Weierstrass curve. In the normal form p(x)+q(x)y, the weights of x and y
are 2 and 3. Replacing x,y by T²,T³ retains the top term. The Weierstrass
equation differs from y²=x³ only in weights below 6, so these leading
coefficients multiply. -/

namespace Fpt.PoonenStoll.AngularComponent
open WeierstrassCurve.Affine Polynomial Module
open scoped Polynomial.Bivariate nonZeroDivisors
noncomputable section

variable {K : Type*} [Field K]

private def weighted (p q : K[X]) : K[X] := expand K 2 p + expand K 2 q * X^3

/-- The two summands in the weighted polynomial have degrees of opposite
parity. In particular its degree dominates that of the y-part. -/
private theorem degree_y_le (p q : K[X]) (hq : q ≠ 0) :
    (expand K 2 q).natDegree + 3 ≤ (weighted p q).natDegree := by
  have hq' := (expand_ne_zero (R:=K) (by decide : 0 < 2)).mpr hq
  have hy : (expand K 2 q * X^3).natDegree = (expand K 2 q).natDegree + 3 := by
    rw [natDegree_mul hq' (pow_ne_zero _ X_ne_zero), natDegree_X_pow]
  by_cases hp : p = 0
  · simp [weighted, hp, hy]
  have hne : (expand K 2 p).natDegree ≠ (expand K 2 q * X^3).natDegree := by
    rw [hy, natDegree_expand, natDegree_expand]
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · rw [weighted, natDegree_add_eq_right_of_natDegree_lt h, hy]
  · rw [weighted, natDegree_add_eq_left_of_natDegree_lt h]
    exact hy ▸ h.le

private theorem weighted_ne_zero_of_y (p q : K[X]) (hq : q ≠ 0) : weighted p q ≠ 0 := by
  intro h
  have hd := degree_y_le p q hq
  rw [h, natDegree_zero] at hd
  omega

variable (W : WeierstrassCurve.Affine K)

private def normal (p q : K[X]) : W.CoordinateRing :=
  p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y

private def coordPoly (z : W.CoordinateRing) : K[X] :=
  weighted ((CoordinateRing.basis W).repr z 0) ((CoordinateRing.basis W).repr z 1)

private theorem coordPoly_normal (p q : K[X]) : coordPoly W (normal W p q) = weighted p q := by
  have hn : normal W p q =
      p • CoordinateRing.basis W 0 + q • CoordinateRing.basis W 1 := by simp [normal]
  rw [coordPoly, hn]
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
    Basis.repr_self_apply, smul_eq_mul]
  norm_num

private def cubic := X^3 + C W.a₂ * X^2 + C W.a₄ * X + C W.a₆
private def linear := C W.a₁ * X + C W.a₃

private theorem normal_mul (p q r s : K[X]) :
    normal W p q * normal W r s =
      normal W (r*p+s*q*cubic W) (r*q+s*(p-q*linear W)) := by
  calc
    normal W p q * normal W r s =
        r • normal W p q + s • (normal W p q * CoordinateRing.mk W Y) := by
      change normal W p q * (r • 1 + s • CoordinateRing.mk W Y) = _
      rw [mul_add, mul_smul_comm, mul_one, mul_smul_comm]
    _ = _ := by
      rw [show normal W p q * CoordinateRing.mk W Y = _ from CoordinateRing.smul_basis_mul_Y p q]
      simp only [normal, cubic, linear, smul_add, add_smul, smul_smul, mul_assoc]
      abel

private def lowerTerms : K[X] :=
  C W.a₂ * X^4 + C W.a₄ * X^2 + C W.a₆ - (C W.a₁ * X^2 + C W.a₃)*X^3

private theorem weighted_mul (p q r s : K[X]) :
    weighted (r*p+s*q*cubic W) (r*q+s*(p-q*linear W)) =
      weighted p q * weighted r s + (expand K 2 q * expand K 2 s) * lowerTerms W := by
  simp only [weighted, cubic, linear, lowerTerms, map_add, map_sub, map_mul, map_pow,
    expand_C, expand_X]
  ring

private theorem leadingCoeff_mul_normal (p q r s : K[X]) :
    (coordPoly W (normal W p q * normal W r s)).leadingCoeff =
      (weighted p q).leadingCoeff * (weighted r s).leadingCoeff := by
  rw [normal_mul, coordPoly_normal, weighted_mul, ← leadingCoeff_mul]
  by_cases hq : q = 0
  · simp [hq]
  by_cases hs : s = 0
  · simp [hs]
  apply leadingCoeff_add_of_degree_lt'
  apply degree_lt_degree
  have hl : (lowerTerms W).natDegree ≤ 5 := by unfold lowerTerms; compute_degree
  have hbd : ((expand K 2 q * expand K 2 s) * lowerTerms W).natDegree ≤
      (expand K 2 q * expand K 2 s).natDegree + (lowerTerms W).natDegree := natDegree_mul_le
  have hprod : (expand K 2 q * expand K 2 s).natDegree ≤
      (expand K 2 q).natDegree + (expand K 2 s).natDegree := natDegree_mul_le
  have hleft := degree_y_le p q hq
  have hright := degree_y_le r s hs
  rw [natDegree_mul (weighted_ne_zero_of_y p q hq) (weighted_ne_zero_of_y r s hs)]
  omega

/-- Leading coefficient at the origin on the affine coordinate ring.
The sign corresponds to taking x,y with leading coefficients 1,1. -/
def coordLeading : W.CoordinateRing →* K where
  toFun z := (coordPoly W z).leadingCoeff
  map_one' := by
    rw [show (1 : W.CoordinateRing) = normal W 1 0 by simp [normal], coordPoly_normal]
    simp [weighted]
  map_mul' u v := by
    obtain ⟨p,q,h⟩ := CoordinateRing.exists_smul_basis_eq u
    obtain ⟨r,s,k⟩ := CoordinateRing.exists_smul_basis_eq v
    change normal W p q = u at h
    change normal W r s = v at k
    rw [← h, ← k, coordPoly_normal, coordPoly_normal]
    exact leadingCoeff_mul_normal W p q r s

theorem coordLeading_ne_zero {z : W.CoordinateRing} (hz : z ≠ 0) : coordLeading W z ≠ 0 := by
  obtain ⟨p,q,h⟩ := CoordinateRing.exists_smul_basis_eq z
  change normal W p q = z at h
  change (coordPoly W z).leadingCoeff ≠ 0
  rw [← h, coordPoly_normal, ne_eq, leadingCoeff_eq_zero]
  by_cases hq : q = 0
  · have hp : p ≠ 0 := by
      intro hp
      apply hz
      rw [← h, hp, hq]
      simp [normal]
    simpa [weighted, hq] using (expand_ne_zero (R:=K) (by decide : 0<2)).mpr hp
  · exact weighted_ne_zero_of_y p q hq

theorem coordLeading_scalar (a : K) :
    coordLeading W (algebraMap K W.CoordinateRing a) = a := by
  have hs : algebraMap K W.CoordinateRing a = normal W (C a) 0 := by
    rw [IsScalarTower.algebraMap_apply K K[X] W.CoordinateRing]
    simp [normal, Algebra.smul_def]
  change (coordPoly W _).leadingCoeff = a
  rw [hs, coordPoly_normal]
  simp [weighted]

/-- Every field embedding preserves the leading coefficient. -/
theorem coordLeading_map {L : Type*} [Field L] (j : K →+* L) (z : W.CoordinateRing) :
    coordLeading (W.map j) (CoordinateRing.map W j z) = j (coordLeading W z) := by
  obtain ⟨p,q,h⟩ := CoordinateRing.exists_smul_basis_eq z
  change normal W p q = z at h
  have hm : CoordinateRing.map W j (normal W p q) = normal (W.map j) (p.map j) (q.map j) := by
    simp only [normal, map_add, CoordinateRing.map_smul, map_one, CoordinateRing.map_mk, map_X]
  change (coordPoly (W.map j) _).leadingCoeff = j (coordPoly W _).leadingCoeff
  rw [← h, hm, coordPoly_normal, coordPoly_normal, ← leadingCoeff_map_of_injective j.injective]
  simp [weighted, Polynomial.map_expand]

/-- Naturality also holds for semilinear maps between Weierstrass charts
that preserve the two coordinates. This form applies to Galois descent. -/
theorem coordLeading_semilinear {L : Type*} [Field L] (V : WeierstrassCurve.Affine L)
    (j : K →+* L) (φ : W.CoordinateRing →+* V.CoordinateRing)
    (hp : ∀ p : K[X], φ (algebraMap K[X] W.CoordinateRing p) =
      algebraMap L[X] V.CoordinateRing (p.map j))
    (hy : φ (CoordinateRing.mk W Y) = CoordinateRing.mk V Y) (z : W.CoordinateRing) :
    coordLeading V (φ z) = j (coordLeading W z) := by
  obtain ⟨p,q,h⟩ := CoordinateRing.exists_smul_basis_eq z
  change normal W p q = z at h
  have hm : φ (normal W p q) = normal V (p.map j) (q.map j) := by
    simp only [normal, Algebra.smul_def, map_add, map_mul, map_one, hp, hy]
  change (coordPoly V _).leadingCoeff = j (coordPoly W _).leadingCoeff
  rw [← h, hm, coordPoly_normal, coordPoly_normal, ← leadingCoeff_map_of_injective j.injective]
  simp [weighted, Polynomial.map_expand]

private theorem denom_isUnit (s : nonZeroDivisors W.CoordinateRing) :
    IsUnit (coordLeading W s.val) :=
  isUnit_iff_ne_zero.mpr (coordLeading_ne_zero W (mem_nonZeroDivisors_iff_ne_zero.mp s.property))

/-- The multiplicative leading coefficient extends to the function field by
taking the quotient of the leading coefficients in any fraction. -/
def functionLeading : W.FunctionField →* K :=
  (IsLocalization.toLocalizationMap (nonZeroDivisors W.CoordinateRing) W.FunctionField).lift
    (denom_isUnit W)

@[simp] theorem functionLeading_coord (z : W.CoordinateRing) :
    functionLeading W (algebraMap W.CoordinateRing W.FunctionField z) = coordLeading W z :=
  (IsLocalization.toLocalizationMap (nonZeroDivisors W.CoordinateRing) W.FunctionField).lift_eq
    (denom_isUnit W) z

@[simp] theorem functionLeading_scalar (a : K) :
    functionLeading W (algebraMap K W.FunctionField a) = a := by
  rw [IsScalarTower.algebraMap_apply K W.CoordinateRing W.FunctionField,
    functionLeading_coord, coordLeading_scalar]

/-- Angular component at the origin on nonzero rational functions. -/
def atOrigin : W.FunctionFieldˣ →* Kˣ := Units.map (functionLeading W)

@[simp] theorem atOrigin_scalar (c : Kˣ) :
    atOrigin W (Units.map (algebraMap K W.FunctionField).toMonoidHom c) = c :=
  Units.ext (functionLeading_scalar W c.val)

/-- Naturality at the origin under extension of the coefficient field. -/
theorem functionLeading_map {L : Type*} [Field L] (j : K →+* L) (z : W.FunctionField) :
    functionLeading (W.map j)
      ((IsFractionRing.map (K:=W.FunctionField) (L:=(W.map j).FunctionField)
        (CoordinateRing.map_injective (W':=W) j.injective)) z) = j (functionLeading W z) := by
  let φ : W.FunctionField →+* (W.map j).FunctionField :=
    IsFractionRing.map (CoordinateRing.map_injective (W':=W) j.injective)
  have h : (functionLeading (W.map j)).comp φ.toMonoidHom =
      j.toMonoidHom.comp (functionLeading W) := by
    apply IsLocalization.monoidHom_ext (nonZeroDivisors W.CoordinateRing)
    ext u
    change functionLeading (W.map j) (φ (algebraMap W.CoordinateRing W.FunctionField u)) =
      j (functionLeading W (algebraMap W.CoordinateRing W.FunctionField u))
    rw [show φ (algebraMap W.CoordinateRing W.FunctionField u) =
      algebraMap (W.map j).CoordinateRing (W.map j).FunctionField (CoordinateRing.map W j u)
      from IsLocalization.map_eq .., functionLeading_coord, functionLeading_coord, coordLeading_map]
  exact DFunLike.congr_fun h z

theorem atOrigin_map {L : Type*} [Field L] (j : K →+* L) (z : W.FunctionFieldˣ) :
    atOrigin (W.map j)
      (Units.map ((IsFractionRing.map (K:=W.FunctionField) (L:=(W.map j).FunctionField)
        (CoordinateRing.map_injective (W':=W) j.injective))).toMonoidHom z) =
      Units.map j.toMonoidHom (atOrigin W z) :=
  Units.ext (functionLeading_map W j z.val)

end
end Fpt.PoonenStoll.AngularComponent
