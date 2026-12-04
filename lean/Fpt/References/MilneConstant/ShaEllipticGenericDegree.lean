import Fpt.References.MilneConstant.ShaEllipticGenericCorrespondence
import WeilConjectures.AlgebraicGeometry.Curve.BaseChange

/-! The normalized elliptic correspondence associated with a Jacobian point
has degree zero on the actual Weierstrass curve over the function field. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicCurve WeierstrassCurve
noncomputable section

private theorem picDegree_of_iso_over {K : Type} [Field K] {X Y : Scheme}
    (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K)) [IsProper g]
    (i : X ≅ Y) (w : i.hom ≫ g = f) (L : Y.Pic) :
    f.picDegree (Pic.map i.hom L) = g.picDegree L := by
  letI : X.Over (Spec (.of K)) := ⟨f⟩
  letI : Y.Over (Spec (.of K)) := ⟨g⟩
  have : IsProper (Y ↘ Spec (.of K)) := ‹IsProper g›
  let V := (fromSkeleton Y.Modules).obj L.val
  have h := Pic.isInvertible L
  letI : V.IsInvertible := Modules.IsInvertible.of_sheafOfModules _
  letI : SheafOfModules.IsInvertible ((Modules.pullback i.hom).obj V) :=
    SheafOfModules.IsInvertible.pullback h
  have mapped : Pic.map i.hom L = Pic.mk ((Modules.pullback i.hom).obj V) := Pic.ext rfl
  rw [mapped, Hom.picDegree_mk, Hom.picDegree_eq]
  have sq : IsPullback i.hom f g (𝟙 (Spec (.of K))) :=
    IsPullback.of_horiz_isIso ⟨w.trans (Category.comp_id _).symm⟩
  exact Modules.degree_pullback_of_isPullback (K:=K) (K':=K) (𝟙 (Spec (.of K))) i.hom sq V

variable {k F : Type} [Field k] [Field F] [Algebra k F]
    (W : WeierstrassCurve k) [W.IsElliptic] (M : CurveModel k F)
local instance : GeometricallyIntegral (W.projModel ↘ Spec (.of k)) :=
  inferInstanceAs (GeometricallyIntegral W.projModelOver)

theorem ellipticFamilyGenericClass_degree (L : (pullback W.projModelOver M.toBase).Pic) :
    (W.map (algebraMap k F)).projModelOver.picDegree (ellipticFamilyGenericClass W M L) =
      picardFibreDegree W.projModelOver (T:=Over.mk M.toBase) L (genericParameter M) := by
  let u := Spec.map (CommRingCat.ofHom (algebraMap k F))
  let i := (W.isPullback_projModelBaseChange (algebraMap k F)).isoPullback
  let N := Pic.map (baseChangeMap W.projModelOver (genericParameter M)) L
  exact picDegree_of_iso_over (W.map (algebraMap k F)).projModelOver (pullback.snd W.projModelOver u)
    i (IsPullback.isoPullback_hom_snd _) N

theorem ellipticCorrespondenceGeneric_degree_zero {J : Over (Spec (.of k))}
    (rep : (picardFunctorDegree (W.projModel ↘ Spec (.of k)) 0).obj.RepresentableBy J)
    (q : Over.mk M.toBase ⟶ J) :
    (W.map (algebraMap k F)).projModelOver.picDegree (ellipticFamilyGenericClass W M
      (jacobianCorrespondence W.projModel W.projModelZero (by simp) rep q).val) = 0 := by
  let L := jacobianCorrespondence W.projModel W.projModelZero (by simp) rep q
  let g := genericParameter M
  let t : Spec (.of F) := IsLocalRing.closedPoint (CommRingCat.of F)
  refine (ellipticFamilyGenericClass_degree W M L.val).trans ?_
  refine (picardFibreDegree_eq_picardPresheafDegree W.projModelOver (T:=Over.mk M.toBase) L.val g t).trans ?_
  have eq := jacobianCorrespondence_spec W.projModel W.projModelZero (by simp) rep q
  exact (congrFun (picardDegree_toPicardFunctor W.projModelOver (T:=Over.mk M.toBase) L.val) (g.left t)).symm.trans <|
    (congrArg (fun z => picardDegree W.projModelOver (T:=Over.mk M.toBase) z (g.left t)) eq).trans
      (picardDegree_picardFunctorDegreeι W.projModelOver 0 (rep.homEquiv q) (g.left t))

end
end Fpt.MilneConstant.ShaTate
