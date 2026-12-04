import Fpt.References.MilneConstant.ShaTauValuationChart
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.PicZero

/-! Tau Ceti's elliptic point-to-Picard equivalence over an arbitrary
field is the line bundle of the actual section minus the zero section. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme WeierstrassCurve
open TauCeti TauCeti.AlgebraicGeometry
noncomputable section
universe u
variable {k : Type u} [Field k] (W : WeierstrassCurve k) [W.IsElliptic]
attribute [local instance] Classical.decEq
local instance : IsDedekindDomain W.toAffine.CoordinateRing :=
  have := Affine.isIntegrallyClosed_coordinateRing W.toAffine
  W.toAffine.isDedekindDomain_coordinateRing_of_isIntegrallyClosed
attribute [local instance high] Scheme.functionFieldBaseAlgebra

def projectiveSectionCodimension (P : W.toAffine.Point) : CodimensionOnePoint W.projModel where
  val := (W.projModelPointsEquiv.symm P).val (IsLocalRing.closedPoint k)
  property := (tauPlace_rational_section W P) ▸
    (W.projModelCodimensionOnePointEquivPlace.symm (W.toAffine.pointEquivDegreeOnePlace P).val).property

theorem projectiveSectionCodimension_eq (P : W.toAffine.Point) :
    W.projModelCodimensionOnePointEquivPlace.symm (W.toAffine.pointEquivDegreeOnePlace P).val =
      projectiveSectionCodimension W P :=
  Subtype.ext (tauPlace_rational_section W P)

theorem pointAddEquivPicZero_section_divisor (P : W.toAffine.Point) :
    (W.pointAddEquivPicZero P : Additive (LineBundleClass W.projModel)) =
      Additive.ofMul (SchemeWeilDivisor.toLineBundleClass Fact.out
        (WeilDivisor.ofPoint (projectiveSectionCodimension W P) -
         WeilDivisor.ofPoint (projectiveSectionCodimension W 0))) := by
  cases P with
  | zero =>
    change (W.pointAddEquivPicZero 0 : Additive (LineBundleClass W.projModel)) =
      Additive.ofMul (SchemeWeilDivisor.toLineBundleClass Fact.out
        (WeilDivisor.ofPoint (projectiveSectionCodimension W 0) -
         WeilDivisor.ofPoint (projectiveSectionCodimension W 0)))
    rw [sub_self,SchemeWeilDivisor.toLineBundleClass_zero,map_zero]
    rfl
  | some x y h =>
    rw [W.coe_pointAddEquivPicZero_some h,← projectiveSectionCodimension_eq,← projectiveSectionCodimension_eq]
    rw [Affine.coe_pointEquivDegreeOnePlace_some,show (W.toAffine.pointEquivDegreeOnePlace 0).val =
      Place.infinity W.toAffine from Affine.coe_pointEquivDegreeOnePlace_zero W.toAffine]

end
end Fpt.MilneConstant.ShaTate
