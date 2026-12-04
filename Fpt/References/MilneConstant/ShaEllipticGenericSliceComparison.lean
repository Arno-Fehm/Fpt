import Fpt.References.MilneConstant.ShaGenericPicardFamilyExt
import Fpt.References.MilneConstant.ShaEllipticGenericDifference
import Fpt.References.MilneConstant.ShaEllipticDivisorClassComparison

/-! The calculation on the generic fibre determines the pullbacks on all
slices. The twist used to normalize at the origin disappears on a field. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicCurve WeierstrassCurve CategoryTheory.MonObj
open scoped CategoryTheory.MonObj
noncomputable section
variable {k F : Type} [Field k] [Field F] [Algebra k F] (W : WeierstrassCurve k) [W.IsElliptic]
    (M : CurveModel k F)
local instance : GeometricallyIntegral (W.projModel ↘ Spec (.of k)) :=
  inferInstanceAs (GeometricallyIntegral W.projModelOver)

theorem genericClass_of_parameter (N : M.C.Pic) :
    ellipticFamilyGenericClass W M (Pic.map (pullback.snd W.projModelOver M.toBase) N) = 1 := by
  let e := W.projModelOver
  let g := genericParameter M
  let u := Spec.map (CommRingCat.ofHom (algebraMap k F))
  let p := pullback.snd e u
  let i := (W.isPullback_projModelBaseChange (algebraMap k F)).isoPullback
  have square : baseChangeMap e g ≫ pullback.snd e M.toBase = p ≫ g.left := by
    simp [baseChangeMap,p,g,u]
  have zero : Pic.map g.left N = 1 := Subsingleton.elim (h:=Pic.subsingleton_spec_field F) _ _
  have inner : Pic.map (baseChangeMap e g) (Pic.map (pullback.snd e M.toBase) N) = 1 :=
    (Pic.map_comp _ _ _).symm.trans <| (congrArg (fun m => Pic.map m N) square).trans <|
      (Pic.map_comp p g.left N).trans ((congrArg (Pic.map p) zero).trans (Pic.map_one p))
  exact (congrArg (Pic.map i.hom) inner).trans (Pic.map_one i.hom)

theorem genericClass_normalizeAtSection (L : (pullback W.projModelOver M.toBase).Pic) :
    ellipticFamilyGenericClass W M (normalizeAtSection M.toBase W.projModelOver W.projModelZero
      (by simp) L).val = ellipticFamilyGenericClass W M L := by
  let N := Pic.map (sectionBaseChange W.projModelOver W.projModelZero (by simp) (Over.mk M.toBase)) L
  change ellipticFamilyGenericClass W M (L / Pic.map (pullback.snd W.projModelOver M.toBase) N) = _
  rw [map_div,genericClass_of_parameter,div_one]

private theorem jacobianCorrespondence_eq_normalizedDifference {J : Over (Spec (.of k))}
    [IsSeparated J.hom]
    (rep : (picardFunctorDegree (W.projModel ↘ Spec (.of k)) 0).obj.RepresentableBy J)
    (a : Over.mk M.toBase ⟶ J) (q : Over.mk M.toBase ⟶ Over.mk W.projModelOver)
    (D : W.projModel.Pic)
    (generic : ellipticFamilyGenericClass W M (jacobianCorrespondence W.projModel
      W.projModelZero (by simp) rep a).val =
      ellipticFamilyGenericClass W M (differenceFamily M.toBase W.projModelOver q D)) :
    jacobianCorrespondence W.projModel W.projModelZero (by simp) rep a =
      normalizeAtSection M.toBase W.projModelOver W.projModelZero (by simp)
        (differenceFamily M.toBase W.projModelOver q D) :=
  normalizedEllipticFamily_ext W M rep _ _
    (ellipticCorrespondenceGeneric_degree_zero W M rep a)
    (generic.trans (genericClass_normalizeAtSection W M _).symm)

/-- One generic divisor calculation for a curve map q suffices to identify
all specializations of the normalized correspondence with pullbacks along q. -/
theorem ellipticSlices_of_genericDifference {J : Over (Spec (.of k))} [IsSeparated J.hom]
    (rep : (picardFunctorDegree (W.projModel ↘ Spec (.of k)) 0).obj.RepresentableBy J)
    (a : Over.mk M.toBase ⟶ J) (q : Over.mk M.toBase ⟶ Over.mk W.projModelOver)
    (D : W.projModel.Pic)
    (generic : ellipticFamilyGenericClass W M (jacobianCorrespondence W.projModel
      W.projModelZero (by simp) rep a).val =
      ellipticFamilyGenericClass W M (differenceFamily M.toBase W.projModelOver q D))
    (t : Spec (.of k) ⟶ W.projModel) (ht : t ≫ W.projModelOver = 𝟙 _) :
    Pic.map (sectionBaseChange W.projModelOver t ht (Over.mk M.toBase))
      (jacobianCorrespondence W.projModel W.projModelZero (by simp) rep a).val =
    Pic.map q.left (Pic.map (translatedDifference W.projModelOver t ht) D /
      Pic.map (translatedDifference W.projModelOver W.projModelZero (by simp)) D) := by
  have eq := jacobianCorrespondence_eq_normalizedDifference W M rep a q D generic
  exact (congrArg (fun z => Pic.map (sectionBaseChange W.projModelOver t ht (Over.mk M.toBase)) z)
    (congrArg Subtype.val eq)).trans
    (normalizedDifferenceFamily_slice M.toBase W.projModelOver q D W.projModelZero t (by simp) ht)

attribute [local instance] Classical.decEq

private abbrev pointDivisorLine (V : WeierstrassCurve k) [V.IsElliptic] (P : V.toAffine.Point) :
    V.projModel.Pic :=
  Pic.ofClosedPoint (C := V.projModel) k
    (ellipticClosedPoint V (projectiveWeierstrassModel V) P)

/-- The generic difference-family class agrees with the point-to-Picard map
used to reconstruct elliptic correspondences. -/
theorem ellipticFamilyGenericClass_difference_origin
    (q : Over.mk M.toBase ⟶ Over.mk W.projModelOver) :
    ellipticFamilyGenericClass W M
      (differenceFamily M.toBase W.projModelOver q (pointDivisorLine W 0)) =
      (projectiveEllipticPointClass (W.map (algebraMap k F))
        (curveMapsEquivFieldPoints M W (Additive.ofMul q))).toMul := by
  let B := W.map (algebraMap k F)
  let P : B.toAffine.Point := curveMapsEquivFieldPoints M W (Additive.ofMul q)
  refine (ellipticFamilyGenericClass_difference_pointLine W M q).trans ?_
  have h := congrArg Additive.toMul (projectiveEllipticPointClass_toPic B P)
  simpa only [map_sub, Divisor.toPic_single, one_zsmul, toMul_sub, toMul_ofMul]
    using h.symm

/-- An elliptic Jacobian correspondence has the point slices of the actual
curve map recovered from its generic class. -/
theorem exists_ellipticCorrespondence_curveMap_point_slice {J : Over (Spec (.of k))}
    [IsSeparated J.hom]
    (rep : (picardFunctorDegree (W.projModel ↘ Spec (.of k)) 0).obj.RepresentableBy J)
    (a : Over.mk M.toBase ⟶ J) :
    ∃ q : Over.mk M.toBase ⟶ Over.mk W.projModelOver, ∀ P : W.toAffine.Point,
      Pic.map (sectionBaseChange W.projModelOver (W.projModelPointsEquiv.symm P).val
        (W.projModelPointsEquiv.symm P).property (Over.mk M.toBase))
        (jacobianCorrespondence W.projModel W.projModelZero (by simp) rep a).val =
      Pic.map q.left (pointDivisorLine W P / pointDivisorLine W 0) := by
  obtain ⟨q, hq, _⟩ := existsUnique_ellipticCorrespondence_curveMap W M rep a
  have eq := jacobianCorrespondence_eq_normalizedDifference W M rep a q (pointDivisorLine W 0)
    (hq.symm.trans (ellipticFamilyGenericClass_difference_origin W M q).symm)
  refine ⟨q, fun P => ?_⟩
  let s := sectionBaseChange W.projModelOver (W.projModelPointsEquiv.symm P).val
    (W.projModelPointsEquiv.symm P).property (Over.mk M.toBase)
  exact (congrArg (Pic.map s) (congrArg Subtype.val eq)).trans
    (normalizedDifferenceFamily_point_slice W M.toBase q P)

end
end Fpt.MilneConstant.ShaTate
