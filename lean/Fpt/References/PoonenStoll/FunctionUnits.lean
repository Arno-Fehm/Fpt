import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Polynomial.Degree.Units

/-! Constants in the elliptic function field. The only units on the affine chart
obtained by removing the origin are the nonzero constants. Thus a generator of a
principal fractional ideal on this chart is determined up to a scalar in the
coefficient field. This works over an imperfect field as well. -/

namespace Fpt.PoonenStoll.PrincipalDivisors

open WeierstrassCurve.Affine Polynomial
open scoped nonZeroDivisors

noncomputable section
variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

/-- In the basis 1,Y, a unit can have neither a Y term nor a positive power
of X since either would give its polynomial norm positive degree. -/
theorem coordinateUnit_isConstant (u : W.CoordinateRingˣ) :
    ∃ c : Kˣ, Units.map (algebraMap K W.CoordinateRing).toMonoidHom c = u := by
  obtain ⟨p, q, hpq⟩ := CoordinateRing.exists_smul_basis_eq (W' := W) u.val
  have hnorm := degree_eq_zero_of_isUnit (u.isUnit.map (Algebra.norm K[X]))
  rw [← hpq, CoordinateRing.degree_norm_smul_basis] at hnorm
  obtain ⟨hp, hq⟩ := max_le_iff.mp hnorm.le
  have hq' : q = 0 := by
    by_contra hn
    have hnonneg : 0 ≤ q.degree := by rw [degree_eq_natDegree hn]; exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
    have hthree : (3 : WithBot ℕ) ≤ 2 • q.degree + 3 :=
      le_add_of_nonneg_left (nsmul_nonneg hnonneg 2)
    exact (by decide : ¬ (3 : WithBot ℕ) ≤ 0) (hthree.trans hq)
  have hp' : p.degree ≤ 0 := by
    by_cases hz : p = 0
    · simp [hz]
    have hnonneg : 0 ≤ p.degree := by rw [degree_eq_natDegree hz]; exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
    rw [two_smul] at hp
    exact (le_add_of_nonneg_right hnonneg).trans hp
  have hconst : algebraMap K W.CoordinateRing (p.coeff 0) = u.val := by
    have eqp := degree_le_zero_iff.mp hp'
    conv at hpq => lhs; rw [eqp, hq', zero_smul, add_zero, Algebra.smul_def, mul_one]
    exact hpq
  have hn : p.coeff 0 ≠ 0 := by
    intro h
    exact u.ne_zero (by simpa [h] using hconst.symm)
  exact ⟨Units.mk0 _ hn, Units.ext hconst⟩

/-- The ambiguity in a generator is a constant, even before extension of scalars. -/
theorem principalIdeal_eq_iff (f h : W.FunctionFieldˣ) :
    toPrincipalIdeal W.CoordinateRing W.FunctionField f =
      toPrincipalIdeal W.CoordinateRing W.FunctionField h ↔
      ∃ c : Kˣ, Units.map (algebraMap K W.FunctionField).toMonoidHom c * f = h := by
  rw [Units.ext_iff, coe_toPrincipalIdeal, coe_toPrincipalIdeal,
    FractionalIdeal.spanSingleton_eq_spanSingleton]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨c, rfl⟩ := coordinateUnit_isConstant W u
    refine ⟨c, Units.ext ?_⟩
    simpa [Units.smul_def, Algebra.smul_def, ← IsScalarTower.algebraMap_apply] using hu
  · rintro ⟨c, rfl⟩
    refine ⟨Units.map (algebraMap K W.CoordinateRing).toMonoidHom c, ?_⟩
    simp [Units.smul_def, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]

/-- Nonzero rational functions modulo nonzero constants. -/
abbrev FunctionsModConstants :=
  W.FunctionFieldˣ ⧸ (Units.map (algebraMap K W.FunctionField).toMonoidHom).range

theorem principalIdeal_ker :
    (toPrincipalIdeal W.CoordinateRing W.FunctionField).ker =
      (Units.map (algebraMap K W.FunctionField).toMonoidHom).range := by
  ext h
  change toPrincipalIdeal W.CoordinateRing W.FunctionField h = 1 ↔ _
  rw [eq_comm, ← map_one (toPrincipalIdeal W.CoordinateRing W.FunctionField),
    principalIdeal_eq_iff]
  simp only [mul_one, MonoidHom.mem_range]

/-- Identifying functions modulo constants with principal fractional ideals
does not require the coefficient field to be algebraically closed. -/
def principalIdealEquiv : FunctionsModConstants W ≃*
    (toPrincipalIdeal W.CoordinateRing W.FunctionField).range :=
  (QuotientGroup.quotientMulEquivOfEq (principalIdeal_ker W).symm).trans
    (QuotientGroup.quotientKerEquivRange _)

@[simp] theorem principalIdealEquiv_mk (f : W.FunctionFieldˣ) :
    (principalIdealEquiv W (QuotientGroup.mk f)).val =
      toPrincipalIdeal W.CoordinateRing W.FunctionField f := rfl

end
end Fpt.PoonenStoll.PrincipalDivisors
