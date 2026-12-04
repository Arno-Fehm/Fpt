import Fpt.References.MilneConstant.ShaWeilRationalPointCentre
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Place

/-! The normalized Weil places and Tau Ceti's projective codimension-one
points give the same support for a rational point divisor. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme WeierstrassCurve
open TauCeti.AlgebraicGeometry
noncomputable section
universe u
variable {k : Type u} [Field k] (W : WeierstrassCurve k) [W.IsElliptic]
attribute [local instance] Classical.decEq ellipticClassDedekind

def projectiveClosedCodimension (x : closedPoints (projectiveWeierstrassModel W).C) :
    CodimensionOnePoint W.projModel :=
  ⟨x.val,Scheme.coheight_eq_one_of_isClosed W.projModelOver x.property⟩

theorem projectiveClosedCodimension_place (x : closedPoints (projectiveWeierstrassModel W).C) :
    W.projModelCodimensionOnePointEquivPlace (projectiveClosedCodimension W x) = modelPlaceEquiv (projectiveWeierstrassModel W) x := by
  let M := projectiveWeierstrassModel W
  apply TauCeti.Place.integers_injective
  ext t
  rw [W.mem_integers_projModelCodimensionOnePointEquivPlace_iff,modelPlaceEquiv_integers]
  change _ ↔ t ∈ (M.placeOfPoint x).toValuationSubring.toSubring
  rw [← M.range_stalk_eq]
  change _ ↔ ∃ a : M.C.presheaf.stalk x.val, M.ffEquiv.symm (algebraMap (M.C.presheaf.stalk x.val) M.C.functionField a) = t
  rw [show M.ffEquiv = W.projModelFunctionFieldEquiv.symm from projectiveWeierstrassModel_field W]
  rfl

theorem projectiveCodimension_point_section (P : W.toAffine.Point) :
    ((W.projModelCodimensionOnePointEquivPlace.symm (W.toAffine.pointEquivDegreeOnePlace P).val).val) =
      (W.projModelPointsEquiv.symm P).val (IsLocalRing.closedPoint k) := by
  let x := ellipticClosedPoint W (projectiveWeierstrassModel W) P
  have hx : W.projModelCodimensionOnePointEquivPlace (projectiveClosedCodimension W x) =
      (W.toAffine.pointEquivDegreeOnePlace P).val :=
    (projectiveClosedCodimension_place W x).trans ((modelPlaceEquiv (projectiveWeierstrassModel W)).apply_symm_apply _)
  exact (congrArg Subtype.val (W.projModelCodimensionOnePointEquivPlace.symm_apply_eq.mpr hx.symm)).trans
    (ellipticClosedPoint_rational_section W P)

end
end Fpt.MilneConstant.ShaTate
