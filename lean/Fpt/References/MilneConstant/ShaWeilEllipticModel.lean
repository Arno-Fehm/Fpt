import Fpt.References.MilneConstant.ShaWeilEllipticPicard
import Nyll.AlgebraicCurves.Models.Construction.BasicPerfectField

/-! A smooth proper geometric model and its rational points, specified
directly from an elliptic Weierstrass function field. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry
noncomputable section
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] (W : WeierstrassCurve k) [W.IsElliptic]

/-- Every elliptic function field has a smooth proper geometric model on
which the class dictionary and finite-flat pullback theorems apply. -/
def geometricWeierstrassModel : AlgebraicCurve.CurveModel k W.toAffine.FunctionField :=
  Classical.choice (AlgebraicCurve.CurveModel.nonempty_of_perfectField k W.toAffine.FunctionField W.toAffine.isFunctionField)

variable (M : AlgebraicCurve.CurveModel k W.toAffine.FunctionField)

/-- All normalized places have degree one over an algebraically closed
field, so the closed points exhaust the elliptic-point dictionary. -/
def ellipticClosedPointEquiv : W.toAffine.Point ≃ closedPoints M.C :=
  W.toAffine.pointEquivDegreeOnePlace.trans <| (Equiv.subtypeUnivEquiv
    fun P : TauCeti.Place k W.toAffine.FunctionField =>
      P.degree_eq_one_of_isAlgClosed_of_isFunctionField W.toAffine.isFunctionField).trans (modelPlaceEquiv M).symm

theorem ellipticClosedPointEquiv_apply (T : W.toAffine.Point) :
    ellipticClosedPointEquiv W M T = ellipticClosedPoint W M T := rfl

/-- Scheme-valued geometric points of the model corresponding to the
ordinary affine points and the origin of the Weierstrass group. -/
def ellipticModelPointEquiv : W.toAffine.Point ≃ {p : Spec (.of k) ⟶ M.C // p ≫ M.toBase = 𝟙 _} :=
  (ellipticClosedPointEquiv W M).trans (pointEquivClosedPoint M.toBase).symm

end
end Fpt.MilneConstant.ShaTate
