import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Determinant
import TauCeti.LinearAlgebra.Matrix.CharpolyFinTwo
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-! The integer governing the trace tests on the elliptic factor. -/
namespace Fpt.MilneConstant.TateGraph
open WeierstrassCurve WeierstrassCurve.Affine TauCeti.Isogeny
noncomputable section
variable {K : Type*} [Field K] [DecidableEq K] [IsSepClosed K]
  {W : WeierstrassCurve K} [W.IsElliptic]

def ellipticCompositionTrace (f : Hom W.toAffine W.toAffine) : ℤ :=
  1 + (f.degree : ℤ) - ((Hom.id W.toAffine - f).degree : ℤ)

/-- Every finite level has the reduction of the same integer trace. -/
theorem trace_torsionLinearMap (f : Hom W.toAffine W.toAffine)
    {N : ℕ} [NeZero N] (hn : (N : K) ≠ 0) :
    LinearMap.trace (ZMod N) _ (f.torsionLinearMap N) =
      (ellipticCompositionTrace f : ZMod N) := by
  obtain ⟨b⟩ := W.nonempty_basis_torsionBy N hn
  let M := LinearMap.toMatrix b b (f.torsionLinearMap N)
  have det : M.det = (f.degree : ZMod N) := by
    rw [show M.det = _ from LinearMap.det_toMatrix b _, Hom.det_torsionLinearMap hn]
  have detDiff : (1 - M).det = ((Hom.id W.toAffine - f).degree : ZMod N) := by
    rw [← Hom.det_torsionLinearMap hn, ← LinearMap.det_toMatrix b, Hom.torsionLinearMap_sub,
      Hom.torsionLinearMap_id, map_sub, LinearMap.toMatrix_id]
  have eq := TauCeti.Matrix.det_smul_sub_smul_one_fin_two M (-1) (-1)
  rw [neg_one_smul, neg_one_smul, neg_sub_neg, detDiff, det] at eq
  rw [LinearMap.trace_eq_matrix_trace (ZMod N) b]
  change M.trace = _
  simp only [ellipticCompositionTrace, Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_natCast]
  linear_combination eq

end
end Fpt.MilneConstant.TateGraph
