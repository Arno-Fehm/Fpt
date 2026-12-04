import Fpt.References.MilneConstant.ShaEllipticGenericCurveMap

/-! A normalized elliptic line bundle on the product is determined by its
degree-zero generic class. This lets generic point-divisor calculations identify
whole families and hence all their specializations. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicCurve WeierstrassCurve
noncomputable section
variable {k F : Type} [Field k] [Field F] [Algebra k F] (W : WeierstrassCurve k) [W.IsElliptic]
    (M : CurveModel k F)
local instance : GeometricallyIntegral (W.projModel ↘ Spec (.of k)) :=
  inferInstanceAs (GeometricallyIntegral W.projModelOver)

private theorem relativeDegreeZero_of_generic (L : (pullback W.projModelOver M.toBase).Pic)
    (h : (W.map (algebraMap k F)).projModelOver.picDegree (ellipticFamilyGenericClass W M L) = 0) :
    L ∈ (picardSubfunctorDegree W.projModelOver 0).obj (.op (Over.mk M.toBase)) := by
  let e := W.projModelOver
  let T := Over.mk M.toBase
  let g := genericParameter M
  let s := IsLocalRing.closedPoint (CommRingCat.of F)
  let d : LocallyConstant T.left ℤ := ⟨picardPresheafDegree e (T:=T) L,
    isLocallyConstant_picardPresheafDegree e (T:=T) L⟩
  letI : PreconnectedSpace T.left := (inferInstance : PreconnectedSpace M.C)
  apply (mem_picardSubfunctorDegree_iff W.projModelOver 0 (T:=T) L).mpr
  intro t
  exact (d.apply_eq_of_preconnectedSpace t (g.left s)).trans <|
    (picardFibreDegree_eq_picardPresheafDegree e (T:=T) L g s).symm.trans <|
    (ellipticFamilyGenericClass_degree W M L).symm.trans h

private theorem represents_normalized_generic_zero {J : Over (Spec (.of k))}
    (rep : (picardFunctorDegree (W.projModel ↘ Spec (.of k)) 0).obj.RepresentableBy J)
    (L : (picardFunctorNormalized W.projModelOver W.projModelZero (by simp)).toFunctor.obj (.op (Over.mk M.toBase)))
    (zero : (W.map (algebraMap k F)).projModelOver.picDegree (ellipticFamilyGenericClass W M L.val) = 0) :
    ∃ q : Over.mk M.toBase ⟶ J, jacobianCorrespondence W.projModel W.projModelZero (by simp) rep q = L := by
  let e := W.projModelOver
  let T := Over.mk M.toBase
  let U : (picardSubfunctorDegree e 0).toFunctor.obj (.op T) :=
    ⟨L.val,relativeDegreeZero_of_generic W M L.val zero⟩
  let z := (toSheafify (fppfTopology.over (Spec (.of k))) (picardSubfunctorDegree e 0).toFunctor).app _ U
  let q := rep.homEquiv.symm z
  refine ⟨q,?_⟩
  apply (bijective_toPicardFunctor_picardFunctorNormalized e W.projModelZero (by simp [e])
    (fun V => isIso_pushforwardUnitMap_pullback_snd_of_geometricallyIntegral V) T).injective
  exact (jacobianCorrespondence_spec W.projModel W.projModelZero (by simp) rep q).trans
    ((congrArg ((picardFunctorDegreeι e 0).hom.app _) (rep.homEquiv.apply_symm_apply z)).trans
      (picardFunctorDegreeι_app_toSheafify e 0 U))

theorem normalizedEllipticFamily_ext {J : Over (Spec (.of k))} [IsSeparated J.hom]
    (rep : (picardFunctorDegree (W.projModel ↘ Spec (.of k)) 0).obj.RepresentableBy J)
    (L K : (picardFunctorNormalized W.projModelOver W.projModelZero (by simp)).toFunctor.obj (.op (Over.mk M.toBase)))
    (zero : (W.map (algebraMap k F)).projModelOver.picDegree (ellipticFamilyGenericClass W M L.val) = 0)
    (equal : ellipticFamilyGenericClass W M L.val = ellipticFamilyGenericClass W M K.val) : L = K := by
  obtain ⟨a,ha⟩ := represents_normalized_generic_zero W M rep L zero
  obtain ⟨b,hb⟩ := represents_normalized_generic_zero W M rep K (equal ▸ zero)
  have ab : a = b := by
    apply ellipticCorrespondence_ext W M rep
    simpa only [ha,hb] using equal
  exact ha.symm.trans ((congrArg (jacobianCorrespondence W.projModel W.projModelZero (by simp) rep) ab).trans hb)

end
end Fpt.MilneConstant.ShaTate
