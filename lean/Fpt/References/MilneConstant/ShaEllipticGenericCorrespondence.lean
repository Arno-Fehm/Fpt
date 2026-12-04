import Fpt.References.MilneConstant.ShaTransposedCorrespondence
import Fpt.References.MilneConstant.ShaProjectiveWeierstrassModel
import Fpt.References.MilneConstant.ShaConstantModelComparisonExtension

/-! Equality of families representing maps to the elliptic Picard scheme
can be tested in the ordinary Picard group of the projective Weierstrass
curve over the function field of the parameter curve. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicCurve WeierstrassCurve
noncomputable section
variable {k F : Type} [Field k] [Field F] [Algebra k F] (W : WeierstrassCurve k) [W.IsElliptic]
    (M : CurveModel k F)

def genericParameter :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k F))) ⟶ Over.mk M.toBase :=
  Over.homMk (arithmeticGenericSource M) (arithmeticGenericSource_comp M)

def ellipticFamilyGenericClass :
    (pullback W.projModelOver M.toBase).Pic →* (W.map (algebraMap k F)).projModel.Pic :=
  (Pic.mapHom (W.isPullback_projModelBaseChange (algebraMap k F)).isoPullback.hom).comp
    (Pic.mapHom (baseChangeMap W.projModelOver (genericParameter M)))

theorem ellipticFamilyGenericClass_eq_iff (L K : (pullback W.projModelOver M.toBase).Pic) :
    ellipticFamilyGenericClass W M L = ellipticFamilyGenericClass W M K ↔
      Pic.map (baseChangeMap W.projModelOver (genericParameter M)) L =
        Pic.map (baseChangeMap W.projModelOver (genericParameter M)) K := by
  let e := (W.isPullback_projModelBaseChange (algebraMap k F)).isoPullback
  let p := baseChangeMap W.projModelOver (genericParameter M)
  change Pic.map e.hom (Pic.map p L) = Pic.map e.hom (Pic.map p K) ↔ _
  constructor
  · intro h
    have eq := congrArg (Pic.map e.inv) h
    simpa only [← Pic.map_comp, e.inv_hom_id_assoc] using eq
  · exact congrArg (Pic.map e.hom)

local instance : GeometricallyIntegral (W.projModel ↘ Spec (.of k)) :=
  inferInstanceAs (GeometricallyIntegral W.projModelOver)

theorem ellipticCorrespondence_ext {J : Over (Spec (.of k))} [IsSeparated J.hom]
    (rep : (picardFunctorDegree (W.projModel ↘ Spec (.of k)) 0).obj.RepresentableBy J)
    {a b : Over.mk M.toBase ⟶ J}
    (eq : ellipticFamilyGenericClass W M (jacobianCorrespondence W.projModel W.projModelZero
      (by simp) rep a).val = ellipticFamilyGenericClass W M (jacobianCorrespondence W.projModel
      W.projModelZero (by simp) rep b).val) : a = b := by
  apply Over.OverMorphism.ext
  have : IsReduced (Over.mk M.toBase).left := (inferInstance : IsReduced M.C)
  change (show M.C ⟶ J.left from a.left) = b.left
  apply ext_of_isDominant_of_isSeparated J.hom (a.w.trans b.w.symm) (arithmeticGenericSource M)
  suffices genericParameter M ≫ a = genericParameter M ≫ b from congrArg CommaMorphism.left this
  apply jacobianCorrespondence_injective W.projModel W.projModelZero (by simp) rep
  let g := genericParameter M
  have ha := jacobianCorrespondence_natural W.projModel W.projModelZero (by simp) rep a g
  have hb := jacobianCorrespondence_natural W.projModel W.projModelZero (by simp) rep b g
  exact ha.symm.trans ((Subtype.ext ((ellipticFamilyGenericClass_eq_iff W M _ _).mp eq)).trans hb)

end
end Fpt.MilneConstant.ShaTate
