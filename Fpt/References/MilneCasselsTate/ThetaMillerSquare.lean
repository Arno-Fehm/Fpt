import Fpt.References.PoonenStoll.ProductMiller
import Fpt.References.MilneCasselsTate.ThetaFunctions
import Fpt.References.PoonenStoll.ChordIdeals

/-! On points killed by two, the square of a normalized Miller function
is a quotient of the three vertical theta sections at P, Q and P+Q. -/

namespace Fpt.MilneCasselsTate.Theta
open Fpt.Kummer Fpt.PoonenStoll Fpt.PoonenStoll.PrincipalDivisors Fpt.PoonenStoll.AngularComponent
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate
noncomputable section
attribute [local instance] Classical.decEq
variable {K : Type} [Field K] (W : WeierstrassCurve K)

theorem leading_vertical (r : K) : atOrigin W.toAffine (vertical W.toAffine r)=1 := by
  let U := W.toAffine
  apply Units.ext
  change functionLeading U (algebraMap U.CoordinateRing U.FunctionField (CoordinateRing.XClass U r)) = 1
  rw [functionLeading_coord]
  let p : K[X] := X-C r
  have hx : CoordinateRing.XClass U r = p • CoordinateRing.basis U 0 := by
    rw [CoordinateRing.basis_zero,Algebra.smul_def,mul_one]
    rfl
  rw [hx]
  change (expand K 2 ((CoordinateRing.basis U).repr (p • CoordinateRing.basis U 0) 0) +
    expand K 2 ((CoordinateRing.basis U).repr (p • CoordinateRing.basis U 0) 1) * X^3).leadingCoeff=1
  simp only [map_smul,Finsupp.smul_apply,Module.Basis.repr_self_apply,smul_eq_mul]
  norm_num [p,expand_X,expand_C,Polynomial.Monic.leadingCoeff (monic_X_pow_sub_C r (by decide : (2:ℕ)≠0))]

theorem miller_diagonal (P : torsionTwo W.toAffine.Point) :
    millerFunction W.toAffine P.val P.val = sectionUnit W P.val := by
  have ht : -P.val = P.val := neg_eq_iff_add_eq_zero.mpr <| by
    simpa only [two_nsmul] using (show 2 • P.val=0 from P.property)
  have eq := congrArg (chordFunction W.toAffine P.val) ht
  cases P with
  | mk P h =>
    cases P with
    | zero => exact (rigidifyUnit W.toAffine).map_one
    | some x y h =>
      change rigidifyUnit W.toAffine (chordFunction W.toAffine _ _) = vertical W.toAffine x
      rw [← eq, chordFunction_opposite, rigidifyUnit_apply, leading_vertical, map_one, div_one]

variable {G : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace W.toAffine.Point] [IsTopologicalAddGroup W.toAffine.Point]
  [DistribMulAction G W.toAffine.Point] (z : cocycles G W.toAffine.Point)

include z in
theorem miller_square (P Q : torsionTwo W.toAffine.Point) :
    (millerFunction W.toAffine P.val Q.val)^2 * sectionUnit W (P+Q).val = sectionUnit W P.val * sectionUnit W Q.val := by
  let m := millerFunction W.toAffine
  have hP : P.val+P.val=0 := by simpa only [two_nsmul] using (show 2 • P.val=0 from P.property)
  have hQ : Q.val+Q.val=0 := by simpa only [two_nsmul] using (show 2 • Q.val=0 from Q.property)
  have c := millerFunction_cocycle W.toAffine z P.val Q.val (P.val+Q.val)
  have d := millerFunction_cocycle W.toAffine z P.val Q.val Q.val
  have hs : Q.val+(P.val+Q.val)=P.val := by rw [add_left_comm, hQ, add_zero]
  have h0 : m P.val 0=1 := by
    cases P with
    | mk P h => cases P <;> exact (rigidifyUnit W.toAffine).map_one
  change m P.val Q.val * m (P.val+Q.val) (P.val+Q.val) = m Q.val (P.val+Q.val) * m P.val (Q.val+(P.val+Q.val)) at c
  change m P.val Q.val * m (P.val+Q.val) Q.val = m Q.val Q.val * m P.val (Q.val+Q.val) at d
  rw [hs] at c
  have sym : m (P.val+Q.val) Q.val = m Q.val (P.val+Q.val) := millerFunction_comm W.toAffine z _ _
  rw [hQ,h0,mul_one,sym] at d
  rw [← miller_diagonal W (P+Q),← miller_diagonal W P,← miller_diagonal W Q]
  change (m P.val Q.val)^2 * m (P.val+Q.val) (P.val+Q.val) = m P.val P.val * m Q.val Q.val
  rw [pow_two,mul_assoc,c,← mul_assoc,d,mul_comm]

end
end Fpt.MilneCasselsTate.Theta
