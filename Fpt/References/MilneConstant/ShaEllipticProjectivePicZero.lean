import Fpt.References.MilneConstant.ShaWeilRationalSectionPicZero
import Fpt.References.MilneConstant.ShaLineBundleDegreeComparison

/-! Rational elliptic points and degree-zero classes on the original projective
Weierstrass curve over any field, using the degree of the relative Picard scheme. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open TauCeti.AlgebraicGeometry WeierstrassCurve
noncomputable section
variable {k : Type} [Field k] (W : WeierstrassCurve k) [W.IsElliptic]
attribute [local instance] Classical.decEq
attribute [local instance high] Scheme.functionFieldBaseAlgebra
local instance : IsDedekindDomain W.toAffine.CoordinateRing :=
  have := Affine.isIntegrallyClosed_coordinateRing W.toAffine
  W.toAffine.isDedekindDomain_coordinateRing_of_isIntegrallyClosed

def projectiveEllipticPointClass : W.toAffine.Point →+ Additive W.projModel.Pic :=
  lineBundleClassMulEquivPic.toAdditive.toAddMonoidHom.comp
    ((LineBundleClass.picZero k W.projModel).subtype.comp W.pointAddEquivPicZero.toAddMonoidHom)

theorem projectiveEllipticPointClass_apply (P : W.toAffine.Point) :
    (projectiveEllipticPointClass W P).toMul = lineBundleClassToPic
      (SchemeWeilDivisor.toLineBundleClass Fact.out
        (WeilDivisor.ofPoint (projectiveSectionCodimension W P) -
         WeilDivisor.ofPoint (projectiveSectionCodimension W 0))) :=
  congrArg (fun z : Additive (LineBundleClass W.projModel) =>
    lineBundleClassToPic z.toMul) (pointAddEquivPicZero_section_divisor W P)

theorem projectiveEllipticPointClass_degree (P : W.toAffine.Point) :
    W.projModelOver.picDegree (projectiveEllipticPointClass W P).toMul = 0 :=
  (lineBundleClassToPic_degree (k:=k) (W.pointAddEquivPicZero P).val.toMul).trans
    (W.pointAddEquivPicZero P).property

/-- Every ordinary line bundle of degree zero on the elliptic curve over the
ground field has a unique expression as the class of a section minus the origin. -/
theorem existsUnique_projectiveEllipticPoint (L : W.projModel.Pic) (zero : W.projModelOver.picDegree L = 0) :
    ∃! P : W.toAffine.Point, (projectiveEllipticPointClass W P).toMul = L := by
  let e : LineBundleClass W.projModel ≃* W.projModel.Pic := lineBundleClassMulEquivPic
  let a := e.symm L
  have ha : e a = L := e.apply_symm_apply L
  have ha₀ : Additive.ofMul a ∈ LineBundleClass.picZero k W.projModel := by
    change LineBundleClass.eulerDegree k a = 0
    exact (lineBundleClassToPic_degree (k:=k) a).symm.trans
      ((congrArg W.projModelOver.picDegree ha).trans zero)
  let b : LineBundleClass.picZero k W.projModel := ⟨_,ha₀⟩
  let P := W.pointAddEquivPicZero.symm b
  have hP : W.pointAddEquivPicZero P = b := W.pointAddEquivPicZero.apply_symm_apply b
  refine ⟨P,(congrArg (fun z : LineBundleClass.picZero k W.projModel => e z.val.toMul) hP).trans ha,?_⟩
  intro Q hQ
  apply W.pointAddEquivPicZero.injective
  apply Subtype.ext
  exact (e.injective (hQ.trans ha.symm)).trans (congrArg Subtype.val hP).symm

def ellipticPointsEquivProjectivePicZero : W.toAffine.Point ≃+
    (picDegreeHom k W.projModel).toAdditive.ker := by
  let f := (projectiveEllipticPointClass W).codRestrict (picDegreeHom k W.projModel).toAdditive.ker
    (fun P => projectiveEllipticPointClass_degree W P)
  refine AddEquiv.ofBijective f ⟨?_,?_⟩
  · intro P Q h
    apply W.pointAddEquivPicZero.injective
    apply Subtype.ext
    exact lineBundleClassMulEquivPic.toAdditive.injective (congrArg Subtype.val h)
  · intro L
    obtain ⟨P,hP,_⟩ := existsUnique_projectiveEllipticPoint W L.val.toMul L.property
    exact ⟨P,Subtype.ext hP⟩

end
end Fpt.MilneConstant.ShaTate
