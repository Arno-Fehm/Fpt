import Fpt.References.MilneConstant.ShaEllipticGenericDegree
import Fpt.References.MilneConstant.ShaEllipticProjectivePicZero
import Fpt.References.MilneConstant.ShaCurvePointRestriction

/-! Reconstruction on the generic fibre: a normalized elliptic correspondence
of degree zero gives a unique actual map from the parameter curve to the
projective elliptic curve. Its generic value represents the line bundle. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicCurve WeierstrassCurve CategoryTheory.MonObj
open scoped WeierstrassCurve.Affine CategoryTheory.MonObj
noncomputable section
attribute [local instance] Classical.decEq
variable {k F : Type} [Field k] [Field F] [Algebra k F]
    (W : WeierstrassCurve k) [W.IsElliptic] (M : CurveModel k F)
local instance : GeometricallyIntegral (W.projModel ↘ Spec (.of k)) :=
  inferInstanceAs (GeometricallyIntegral W.projModelOver)

theorem existsUnique_curve_map_of_generic_class (L : (W.map (algebraMap k F)).projModel.Pic)
    (degree : (W.map (algebraMap k F)).projModelOver.picDegree L = 0) :
    ∃! q : Over.mk M.toBase ⟶ Over.mk W.projModelOver,
      (projectiveEllipticPointClass (W.map (algebraMap k F))
        (curveMapsEquivFieldPoints M W (Additive.ofMul q))).toMul = L := by
  let e := curveMapsEquivFieldPoints M W
  obtain ⟨P,hP,unique⟩ := existsUnique_projectiveEllipticPoint (W.map (algebraMap k F)) L degree
  refine ⟨(e.symm P).toMul,?_,?_⟩
  · exact (congrArg (fun z => (projectiveEllipticPointClass (W.map (algebraMap k F)) z).toMul)
      (e.apply_symm_apply P)).trans hP
  · intro q hq
    exact congrArg Additive.toMul (e.injective ((unique _ hq).trans (e.apply_symm_apply P).symm))

theorem existsUnique_ellipticCorrespondence_curveMap {J : Over (Spec (.of k))}
    (rep : (picardFunctorDegree (W.projModel ↘ Spec (.of k)) 0).obj.RepresentableBy J)
    (a : Over.mk M.toBase ⟶ J) :
    ∃! q : Over.mk M.toBase ⟶ Over.mk W.projModelOver,
      (projectiveEllipticPointClass (W.map (algebraMap k F))
        (curveMapsEquivFieldPoints M W (Additive.ofMul q))).toMul =
        ellipticFamilyGenericClass W M
          (jacobianCorrespondence W.projModel W.projModelZero (by simp) rep a).val :=
  existsUnique_curve_map_of_generic_class W M _ (ellipticCorrespondenceGeneric_degree_zero W M rep a)

end
end Fpt.MilneConstant.ShaTate
