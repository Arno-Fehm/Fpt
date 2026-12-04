import Fpt.References.PoonenStoll.AngularEvaluation
import Fpt.References.PoonenStoll.FunctionBaseChange

/-! Polynomial coordinates for a fraction on the affine chart and their behavior
under a specified embedding of coefficient fields. -/

namespace Fpt.PoonenStoll.EllipticFunction
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate WeierstrassCurve.Affine nonZeroDivisors
variable {K L : Type*} [Field K] [Field L] (W : WeierstrassCurve K)

/-- The regular function whose value at `(r,s)` is `A(r) + s*B(r)`. -/
def affineChart (A B : K[X]) : W.toAffine.CoordinateRing :=
  A • (1 : W.toAffine.CoordinateRing) + B • CoordinateRing.mk W.toAffine Y

theorem affineChart_ne_zero_iff (A B : K[X]) : affineChart W A B ≠ 0 ↔ A ≠ 0 ∨ B ≠ 0 := by
  rw [← not_and_or]
  apply not_congr
  constructor
  · exact CoordinateRing.smul_basis_eq_zero
  · rintro ⟨rfl,rfl⟩
    simp [affineChart]

/-- Every nonzero rational function admits a presentation by four polynomials
in one variable, with neither numerator nor denominator identically zero. -/
theorem exists_affineChart_fraction (f : W.toAffine.FunctionField) (hf : f ≠ 0) :
    ∃ A B C D : K[X], (A ≠ 0 ∨ B ≠ 0) ∧ (C ≠ 0 ∨ D ≠ 0) ∧
      f = algebraMap W.toAffine.CoordinateRing _ (affineChart W A B) /
        algebraMap W.toAffine.CoordinateRing _ (affineChart W C D) := by
  obtain ⟨n,d,hd,eq⟩ := IsFractionRing.div_surjective (A := W.toAffine.CoordinateRing) f
  obtain ⟨A,B,hAB⟩ := CoordinateRing.exists_smul_basis_eq n
  obtain ⟨C,D,hCD⟩ := CoordinateRing.exists_smul_basis_eq d
  change affineChart W A B = n at hAB
  change affineChart W C D = d at hCD
  have hn : n ≠ 0 := by rintro rfl; exact hf (by simpa using eq.symm)
  refine ⟨A,B,C,D,(affineChart_ne_zero_iff W A B).mp ?_,(affineChart_ne_zero_iff W C D).mp ?_, ?_⟩
  · rwa [hAB]
  · rw [hCD]
    exact nonZeroDivisors.ne_zero hd
  · simpa only [hAB,hCD] using eq.symm

theorem affineValue_affineChart [W.IsElliptic] {r s : K} (h : W.toAffine.Nonsingular r s)
    (A B : K[X]) : AngularComponent.affineValue W h (affineChart W A B) = A.eval r + s * B.eval r := by
  let ev := AngularComponent.affineValue W h
  have hp (p : K[X]) : ev (algebraMap K[X] W.toAffine.CoordinateRing p) = p.eval r := by
    change CoordinateRing.evalAlgHom _ (AdjoinRoot.of W.toAffine.polynomial p) = _
    rw [← AdjoinRoot.mk_C]
    change CoordinateRing.evalAlgHom _ (CoordinateRing.mk W.toAffine (Polynomial.C p)) = _
    rw [CoordinateRing.evalAlgHom_mk]
    simp [evalEval_C]
  have hy : ev (CoordinateRing.mk W.toAffine Y) = s := CoordinateRing.evalAlgHom_root _
  change ev (A • (1 : W.toAffine.CoordinateRing) + B • CoordinateRing.mk W.toAffine Y) = _
  rw [map_add, Algebra.smul_def, Algebra.smul_def, mul_one, map_mul, hp, hp, hy, mul_comm]

theorem extendFunction_affineChart {V : WeierstrassCurve L} (j : K →+* L) (e : W.map j = V)
    (A B : K[X]) :
    extendFunction W j e (algebraMap W.toAffine.CoordinateRing _ (affineChart W A B)) =
      algebraMap V.toAffine.CoordinateRing _ (affineChart V (A.map j) (B.map j)) := by
  subst V
  rw [extendFunction_coord]
  simp only [affineChart, map_add, CoordinateRing.map_smul, map_one, CoordinateRing.map_mk, map_X]

end
end Fpt.PoonenStoll.EllipticFunction
