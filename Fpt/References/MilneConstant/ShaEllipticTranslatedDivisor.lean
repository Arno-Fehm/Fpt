import Fpt.References.MilneConstant.ShaWeilRationalPointCentre
import Fpt.References.MilneConstant.ShaEllipticDifferenceFamily
import Fpt.References.MilneConstant.ShaSemilinearDivisor
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.GroupLaw

/-! Reflection about a rational point pulls the origin divisor back to the
divisor of that point. This computes the slices of the difference family. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open WeierstrassCurve CategoryTheory.MonoidalCategory CategoryTheory.MonObj
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open scoped AlgebraicGeometry.Scheme.Modules
noncomputable section
attribute [local instance] Classical.decEq
variable {k : Type} [Field k] (W : WeierstrassCurve k) [W.IsElliptic]

private abbrev sectionOver (P : W.toAffine.Point) :=
  W.projModelPointsMulEquiv.symm (Multiplicative.ofAdd P)

private def reflectionOver (P : W.toAffine.Point) :
    Over.mk W.projModelOver ⟶ Over.mk W.projModelOver :=
  (toUnit (Over.mk W.projModelOver) ≫ sectionOver W P) / 𝟙 _

private theorem reflectionOver_comp {T : Over (Spec (.of k))} (f : T ⟶ Over.mk W.projModelOver)
    (P : W.toAffine.Point) : f ≫ reflectionOver W P = (toUnit T ≫ sectionOver W P) / f := by
  unfold reflectionOver
  rw [GrpObj.comp_div, Category.comp_id, ← Category.assoc, comp_toUnit]

private def reflectionIso (P : W.toAffine.Point) : W.projModel ≅ W.projModel := by
  have square : reflectionOver W P ≫ reflectionOver W P = 𝟙 _ := by
    rw [reflectionOver_comp, reflectionOver]
    exact div_div_cancel _ _
  exact ⟨(reflectionOver W P).left, (reflectionOver W P).left,
    congrArg CommaMorphism.left square, congrArg CommaMorphism.left square⟩

private theorem section_comp_reflection (P Q : W.toAffine.Point) :
    sectionOver W Q ≫ reflectionOver W P = sectionOver W (P - Q) := by
  rw [reflectionOver_comp, toUnit_unit, Category.id_comp]
  exact (W.projModelPointsMulEquiv.symm.map_div _ _).symm

private abbrev closedPoint (P : W.toAffine.Point) : closedPoints W.projModel :=
  ellipticClosedPoint W (projectiveWeierstrassModel W) P

local notation "pt" => closedPoint W

theorem translatedDifference_originDivisor (P : W.toAffine.Point) :
    Pic.map (translatedDifference W.projModelOver (W.projModelPointsEquiv.symm P).val
      (W.projModelPointsEquiv.symm P).property) (Pic.ofClosedPoint k (pt 0)) =
      Pic.ofClosedPoint k (pt P) := by
  let e := reflectionIso W P
  have image : ShaExt.imageClosedPoint e (closedPoint W P) = closedPoint W 0 := by
    apply Subtype.ext
    change e.hom (closedPoint W P).val = (closedPoint W 0).val
    rw [ellipticClosedPoint_rational_section,ellipticClosedPoint_rational_section]
    have h := section_comp_reflection W P P
    rw [sub_self] at h
    exact congrArg (fun g : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk W.projModelOver =>
      g.left (IsLocalRing.closedPoint k)) h
  have h := ShaExt.pullback_point_pic (k:=k) e (closedPoint W P)
  rw [image] at h
  exact h

/-- The origin-normalized family of translated divisors restricts at each
rational point to the pullback of its degree-zero point class. -/
theorem normalizedDifferenceFamily_point_slice {C : Scheme} (c : C ⟶ Spec (.of k))
    (q : Over.mk c ⟶ Over.mk W.projModelOver) (P : W.toAffine.Point) :
    Pic.map (sectionBaseChange W.projModelOver (W.projModelPointsEquiv.symm P).val
      (W.projModelPointsEquiv.symm P).property (Over.mk c))
      (normalizeAtSection c W.projModelOver W.projModelZero (by simp)
        (differenceFamily c W.projModelOver q (Pic.ofClosedPoint k (pt 0)))).val =
    Pic.map q.left (Pic.ofClosedPoint k (pt P) / Pic.ofClosedPoint k (pt 0)) := by
  have zero := translatedDifference_originDivisor W (0 : W.toAffine.Point)
  have h : W.projModelPointsEquiv.symm 0 = ⟨W.projModelZero, W.projModelZero_projModelOver⟩ :=
    W.projModelPointsEquiv.symm_apply_eq.mpr W.projModelPointsEquiv_projModelZero.symm
  rw [h] at zero
  rw [normalizedDifferenceFamily_slice,translatedDifference_originDivisor,zero]

private theorem originKernel : W.projModelZero.ker =
    IdealSheafData.vanishingIdeal ⟨{(pt 0).val}, (pt 0).property⟩ := by
  have hr : Set.range W.projModelZero = {(pt 0).val} := by
    rw [ellipticClosedPoint_origin_over_field]
    exact Set.range_eq_singleton fun z => congrArg W.projModelZero (Subsingleton.elim z _)
  rw [Scheme.Hom.ker_eq_vanishingIdeal]
  congr 1
  apply TopologicalSpace.Closeds.ext
  change closure (Set.range W.projModelZero) = {(pt 0).val}
  rw [hr, (pt 0).property.closure_eq]

/-- Formation of the origin divisor line bundle commutes with extension of
the field, including extension to the function field of the parameter curve. -/
theorem originDivisor_baseChange {F : Type} [Field F] (f : k →+* F) :
    Pic.map (W.projModelBaseChange f) (Pic.ofClosedPoint k (pt 0)) =
      Pic.ofClosedPoint F (closedPoint (W.map f) 0) := by
  let Z := closedPoint (W.map f) 0
  let I := IdealSheafData.vanishingIdeal ⟨{(pt 0).val}, (pt 0).property⟩
  let J := IdealSheafData.vanishingIdeal ⟨{Z.val}, Z.property⟩
  let π := W.projModelBaseChange f
  have eq : I.comap π = J := by
    dsimp only [I, J, Z, π]
    rw [← originKernel W, ← originKernel (W.map f)]
    rw [← (W.isPullback_projModelZero_projModelBaseChange f).isoPullback_hom_fst,
      Scheme.Hom.ker_comp_of_isIso,IdealSheafData.ker_fst_of_isClosedImmersion]
  have hI : I.IsInvertible := isInvertible_vanishingIdeal_of_isClosed W.projModelOver (pt 0).property
  have hJ : J.IsInvertible := isInvertible_vanishingIdeal_of_isClosed (W.map f).projModelOver Z.property
  have : I.toModulesᵛ.IsInvertible := hI.isInvertible_dual_toModules
  have : J.toModulesᵛ.IsInvertible := hJ.isInvertible_dual_toModules
  obtain ⟨e⟩ := hI.nonempty_pullback_dual_toModules_iso π (eq.symm ▸ hJ)
  change Pic.mapHom π (Pic.ofIsInvertible I.toModulesᵛ) = Pic.ofIsInvertible J.toModulesᵛ
  apply Pic.eq_iff_nonempty_iso.2
  exact ⟨fromSkeletonToSkeletonIso _ ≪≫
    (Modules.pullback π).mapIso (Pic.ofIsInvertibleIso _) ≪≫ e ≪≫
    eqToIso (congrArg (fun L => L.toModulesᵛ) eq) ≪≫ (Pic.ofIsInvertibleIso _).symm⟩

end
end Fpt.MilneConstant.ShaTate
