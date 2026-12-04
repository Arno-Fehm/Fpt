import Fpt.Section03.CharThree.UnramifiedHalves
import Fpt.Section03.General.AbsoluteInertia
import Fpt.Section03.General.DVRComparison

/-! Reduction on geometric two-torsion in characteristic three. The cubic
defining x-coordinates of two-torsion has leading coefficient four, which
is one in characteristic three. Thus the x-coordinate of a nonzero
two-torsion point on an integral model is integral over the valuation ring.
This argument works for every good Weierstrass model, including ordinary
elliptic curves that cannot be put in the short form of the manuscript. -/

namespace Fpt.MilneGoodReduction
open Fpt.CharThree Fpt.CompletedPlace Fpt.EllipticGalois Fpt.LocalRamification
open Fpt.EllipticReduction WeierstrassCurve WeierstrassCurve.Affine Polynomial
noncomputable section
attribute [local instance] Classical.decEq

section FiniteLevel
variable {L : Type*} [Field L] [CharP L 3] [DecidableEq L] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation L Γ) [IsDiscreteValuationRing v.integer]
variable (W : WeierstrassCurve L)
local notation "O" => v.integer

/-- Every affine two-torsion point on an integral model has integral abscissa. -/
theorem twoTorsion_x_integral [W.IsIntegral O] {x y : L} (h : W.toAffine.Nonsingular x y)
    (h₂ : Point.some x y h + Point.some x y h = 0) : v x ≤ 1 := by
  let U := integralModel O W
  let f : O[X] := X^3 + (C U.b₂ * X^2 + C (2*U.b₄) * X + C U.b₆)
  have hm : f.Monic := by
    apply monic_X_pow_add
    compute_degree
    decide
  have eqn := Point.isRoot_twoTorsionPolynomial_of_add_self h h₂
  rw [IsRoot.def, eval_toPoly_twoTorsionPolynomial] at eqn
  have h4 : (4 : L) = 1 := by linear_combination (CharP.cast_eq_zero L 3)
  rw [h4, one_mul] at eqn
  have hi : IsIntegral O x := by
    refine ⟨f,hm,?_⟩
    change f.eval₂ (algebraMap O L) x = 0
    simp only [f, eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, map_mul, map_ofNat, eval₂_ofNat,
      U, integralModel_b₂_eq, integralModel_b₄_eq, integralModel_b₆_eq]
    linear_combination eqn
  obtain ⟨u, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact u.property

/-- No point of order two lies in the kernel of reduction at a good place. -/
theorem reduction_kernel_two [W.HasGoodReduction O] (T : W.toAffine.Point)
    (h₂ : 2 • T = 0) (hred : reductionHom O W T = 0) : T = 0 := by
  cases T with
  | zero => rfl
  | some x y h =>
    rw [two_nsmul] at h₂
    exact False.elim (((reducePoint_some_eq_zero_iff O W h).mp hred)
      ((normalized_le_one_iff v x).mpr (twoTorsion_x_integral v W h h₂)))

end FiniteLevel

section BaseChange
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {Γ Λ : Type*}
  [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Λ]
  (v : Valuation K Γ) (w : Valuation L Λ) [IsDiscreteValuationRing v.integer]
  [IsDiscreteValuationRing w.integer]
  (hle : ∀ x : K, v x ≤ 1 → w (algebraMap K L x) ≤ 1)
  (hunit : ∀ x : K, v x = 1 → w (algebraMap K L x) = 1)

include hle hunit in
/-- Good reduction persists in extensions of valued fields whose integral
rings are DVRs. The same integral equation retains unit discriminant. -/
theorem goodReduction_baseChange (W : WeierstrassCurve K) [W.HasGoodReduction v.integer] :
    (W.baseChange L).HasGoodReduction w.integer := by
  let f := algebraMap K L
  let j : v.integer →+* w.integer := {
    toFun x := ⟨f x.val,hle x.val x.property⟩
    map_zero' := Subtype.ext (map_zero f)
    map_one' := Subtype.ext (map_one f)
    map_add' x y := Subtype.ext (map_add f x.val y.val)
    map_mul' x y := Subtype.ext (map_mul f x.val y.val) }
  have hj : (algebraMap w.integer L).comp j = f.comp (algebraMap v.integer K) :=
    RingHom.ext fun _ => rfl
  let : (W.baseChange L).IsIntegral w.integer := by
    refine ⟨(integralModel v.integer W).map j,?_⟩
    change W.map f = ((integralModel v.integer W).map j).map (algebraMap w.integer L)
    rw [WeierstrassCurve.map_map, hj, ← WeierstrassCurve.map_map]
    exact congrArg (fun U : WeierstrassCurve K => U.map f) (baseChange_integralModel_eq v.integer W).symm
  apply goodReduction_of_unit_discriminant
  apply (normalized_unit_iff w _).mpr
  change w ((W.map f).Δ) = 1
  rw [map_Δ]
  exact hunit _ ((normalized_unit_iff v _).mp (HasGoodReduction.goodReduction (R := v.integer)))

end BaseChange
end
end Fpt.MilneGoodReduction
