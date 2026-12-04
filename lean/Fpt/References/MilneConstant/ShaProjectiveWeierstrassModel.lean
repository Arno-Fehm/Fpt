import Fpt.References.MilneConstant.ShaWeilModelOnScheme
import Fpt.References.MilneConstant.ShaWeilFlatField
import Fpt.References.MilneConstant.ShaCurveGenericMap
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Smooth
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Integral

/-! The smooth proper model used for elliptic divisor classes may be chosen
to be the original projective Weierstrass curve, with the same pullback of
functions used for evaluating its generic point. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicCurve WeierstrassCurve
noncomputable section
universe u
variable {k : Type u} [Field k] (W : WeierstrassCurve k) [W.IsElliptic]

def projectiveWeierstrassModel : CurveModel k W.toAffine.FunctionField :=
  modelOnScheme W.projModelOver W.projModelFunctionFieldEquiv.symm (fun t => by
    apply W.projModelFunctionFieldEquiv.injective
    rw [W.projModelFunctionFieldEquiv.apply_symm_apply]
    exact (W.projModelFunctionFieldEquiv_baseRingToFunctionField t).symm)

theorem projectiveWeierstrassModel_curve : (projectiveWeierstrassModel W).C = W.projModel := rfl

theorem projectiveWeierstrassModel_field :
    (projectiveWeierstrassModel W).ffEquiv = W.projModelFunctionFieldEquiv.symm :=
  modelOnScheme_field ..

variable {C : Scheme.{u}} [C.Over (Spec (.of k))] [IsIntegral C]
    (q : C ⟶ W.projModel) [IsFinite q] [Flat q] [q.IsOver (Spec (.of k))] [IsDominant q]

attribute [local instance] modelClassOver
local instance : IsFinite (show C ⟶ (projectiveWeierstrassModel W).C from q) := ‹IsFinite q›
local instance : Flat (show C ⟶ (projectiveWeierstrassModel W).C from q) := ‹Flat q›
local instance : (show C ⟶ (projectiveWeierstrassModel W).C from q).IsOver (Spec (.of k)) :=
  ‹q.IsOver (Spec (.of k))›

theorem projectiveWeierstrassModel_pullback
    (constants : algebraMap k C.functionField = (C ↘ Spec (.of k)).functionFieldConstants) :
    flatModelFunctionFieldMap (projectiveWeierstrassModel W) q constants = curveMapPullback W q := by
  apply AlgHom.ext
  intro t
  rfl

end
end Fpt.MilneConstant.ShaTate
