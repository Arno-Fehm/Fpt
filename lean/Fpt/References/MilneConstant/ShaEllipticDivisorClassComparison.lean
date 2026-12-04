import Fpt.References.MilneConstant.ShaEllipticProjectivePicZero
import Fpt.References.MilneConstant.ShaPointIdealDivisor
import Fpt.References.MilneConstant.ShaWeilRationalPointCentre

/-! The point-to-Picard map used on an arbitrary generic elliptic fibre agrees,
over the geometric constants, with the point class used to compute Weil characters. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme WeierstrassCurve
open TauCeti.AlgebraicGeometry
noncomputable section
variable {k : Type} [Field k] (W : WeierstrassCurve k) [W.IsElliptic]
attribute [local instance] Classical.decEq

private abbrev projectiveClosedPoint (P : W.toAffine.Point) : closedPoints W.projModel :=
  ellipticClosedPoint W (projectiveWeierstrassModel W) P

private theorem ellipticDivisorialMap_ofPoint (P : W.toAffine.Point) :
    divisorialPicardMap (X:=W.projModel) Fact.out (WeilDivisor.ofPoint (projectiveSectionCodimension W P)) =
      Additive.ofMul (Pic.ofClosedPoint k (projectiveClosedPoint W P)) := by
  let s := (W.projModelPointsEquiv.symm P).val
  have : IsClosedImmersion s := Scheme.Hom.TauCeti.isClosedImmersion_of_comp_eq_id s
    (W.projModelPointsEquiv.symm P).property
  exact divisorialPicardMap_ofPoint Fact.out s (projectiveSectionCodimension W P)
    (projectiveClosedPoint W P) rfl (ellipticClosedPoint_rational_section W P)

theorem projectiveEllipticPointClass_toPic (P : W.toAffine.Point) :
    projectiveEllipticPointClass W P = Divisor.toPic k W.projModel
      (Finsupp.single (projectiveClosedPoint W P) 1 -
       Finsupp.single (projectiveClosedPoint W 0) 1) := by
  have h := congrArg Additive.ofMul (projectiveEllipticPointClass_apply W P)
  change projectiveEllipticPointClass W P = divisorialPicardMap (X:=W.projModel) Fact.out _ at h
  simpa only [map_sub,ellipticDivisorialMap_ofPoint,Divisor.toPic_single,one_zsmul] using h

theorem projectiveEllipticPointClass_eq_geometric [IsAlgClosed k] (P : W.toAffine.Point) :
    projectiveEllipticPointClass W P =
      (ellipticPointPicard W (projectiveWeierstrassModel W) P).val :=
  (projectiveEllipticPointClass_toPic W P).trans
    (ellipticPointPicard_apply W (projectiveWeierstrassModel W) P).symm

end
end Fpt.MilneConstant.ShaTate
