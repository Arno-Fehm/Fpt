import Fpt.References.MilneConstant.ShaWeilRationalSectionPicZero
import Fpt.References.MilneConstant.ShaLineBundleGroupComparison
import Fpt.References.MilneConstant.ShaPicardTateJacobian

/-! Over an arbitrary field, the section-divisor construction identifies the
two-primary torsion of the projective elliptic Picard group with the
two-primary torsion of the rational elliptic points. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme AddCommGroup
open TauCeti.AlgebraicGeometry WeierstrassCurve
noncomputable section
variable {k : Type} [Field k] (W : WeierstrassCurve k) [W.IsElliptic]
attribute [local instance] Classical.decEq
attribute [local instance high] Scheme.functionFieldBaseAlgebra
local instance : IsDedekindDomain W.toAffine.CoordinateRing :=
  have := Affine.isIntegrallyClosed_coordinateRing W.toAffine
  W.toAffine.isDedekindDomain_coordinateRing_of_isIntegrallyClosed

private def ellipticBundleDegree : LineBundleClass W.projModel →* Multiplicative ℤ :=
  (LineBundleClass.eulerDegreeHom k W.projModel).toMultiplicative

private def pointsEquivDegreeKernel :
    W.toAffine.Point ≃+ Additive (ellipticBundleDegree W).ker :=
  W.pointAddEquivPicZero

/-- Every Picard torsion class comes from a unique rational torsion point. -/
def ellipticSectionTorsionEquiv (m : ℕ) (hm : m ≠ 0) :
    AddSubgroup.torsionBy W.toAffine.Point (m : ℤ) ≃+
      AddSubgroup.torsionBy (Additive W.projModel.Pic) (m : ℤ) :=
  ((AddSubgroup.torsionByCongr (pointsEquivDegreeKernel W) _).trans
    (ShaExt.torsionEquivDegreeZero (ellipticBundleDegree W) hm).symm).trans
    (AddSubgroup.torsionByCongr lineBundleClassMulEquivPic.toAdditive _)

theorem ellipticSectionTorsionEquiv_apply (m : ℕ) (hm : m ≠ 0)
    (x : AddSubgroup.torsionBy W.toAffine.Point (m : ℤ)) :
    ((ellipticSectionTorsionEquiv W m hm x).val).toMul = lineBundleClassToPic
      (SchemeWeilDivisor.toLineBundleClass Fact.out
        (WeilDivisor.ofPoint (projectiveSectionCodimension W x.val) -
         WeilDivisor.ofPoint (projectiveSectionCodimension W 0))) := by
  exact congrArg (fun z : Additive (LineBundleClass W.projModel) =>
    lineBundleClassToPic z.toMul) (pointAddEquivPicZero_section_divisor W x.val)

/-- The two-adic comparison uses the actual section-divisor class in each coordinate. -/
def ellipticSectionTateEquiv :
    tateModule 2 W.toAffine.Point ≃ₗ[ℤ_[2]] tateModule 2 (Additive W.projModel.Pic) :=
  ((tateModule.congr (pointsEquivDegreeKernel W)).trans
    (ShaExt.tateDegreeZero (ellipticBundleDegree W)).symm).trans
    (tateModule.congr lineBundleClassMulEquivPic.toAdditive)

theorem ellipticSectionTateEquiv_coord (x : tateModule 2 W.toAffine.Point) (n : ℕ) :
    ((ellipticSectionTateEquiv W x).val n).toMul = lineBundleClassToPic
      (SchemeWeilDivisor.toLineBundleClass Fact.out
        (WeilDivisor.ofPoint (projectiveSectionCodimension W (x.val n)) -
         WeilDivisor.ofPoint (projectiveSectionCodimension W 0))) :=
  ellipticSectionTorsionEquiv_apply W (2^n) (by positivity)
    ⟨x.val n, by exact_mod_cast tateModule.pow_zsmul_coe x n⟩

end
end Fpt.MilneConstant.ShaTate
