import Fpt.References.MilneConstant.ShaKummerDividedPic
import WeilConjectures.AlgebraicGeometry.Curve.PicRestrictionPointLift
import WeilConjectures.Mathlib.AlgebraicGeometry.OrderOfVanishing

/-! Pullback of divisor line bundles along semilinear automorphisms of a
smooth curve. The automorphism need not fix the constant field pointwise. -/
namespace Fpt.MilneConstant.ShaExt
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped AlgebraicGeometry.Scheme.Modules
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
  {C : Scheme.{u}} [C.Over (Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]

def imageClosedPoint (γ : C ≅ C) (P : closedPoints C) : closedPoints C :=
  ⟨γ.hom P.1, by
    change IsClosed ({γ.hom P.1} : Set C)
    simpa only [Set.image_singleton, Hom.homeomorph_apply] using γ.hom.homeomorph.isClosedMap {P.1} P.2⟩

omit [IsAlgClosed k] in
/-- Pulling a point ideal back gives the ideal of its inverse image. -/
theorem pullback_point_pic (γ : C ≅ C) (P : closedPoints C) :
    Pic.mapHom γ.hom (Pic.ofClosedPoint k (imageClosedPoint γ P)) = Pic.ofClosedPoint k P := by
  let Q := imageClosedPoint γ P
  let I := IdealSheafData.vanishingIdeal (X:=C) ⟨{P.val},P.2⟩
  let J := IdealSheafData.vanishingIdeal (X:=C) ⟨{Q.val},Q.2⟩
  have hmap : I.map γ.hom = J := by
    dsimp only [I]
    rw [IdealSheafData.map_vanishingIdeal]
    apply congrArg IdealSheafData.vanishingIdeal
    apply SetLike.coe_injective
    change closure (γ.hom.base '' {P.val}) = {Q.val}
    rw [Set.image_singleton]
    exact Q.2.closure_eq
  have hcomap : J.comap γ.hom = I := by rw [← hmap, IdealSheafData.comap_map]
  have hI : I.IsInvertible := isInvertible_vanishingIdeal_of_smoothOfRelativeDimension_one
    (C ↘ Spec (.of k)) P.2
  have hJ : J.IsInvertible := isInvertible_vanishingIdeal_of_smoothOfRelativeDimension_one
    (C ↘ Spec (.of k)) Q.2
  have hJ' : (J.comap γ.hom).IsInvertible := hcomap.symm ▸ hI
  have := hI.isInvertible_dual_toModules
  have := hJ.isInvertible_dual_toModules
  obtain ⟨e⟩ := hJ.nonempty_pullback_dual_toModules_iso γ.hom hJ'
  change Pic.mapHom γ.hom (Pic.ofIsInvertible J.toModulesᵛ) = Pic.ofIsInvertible I.toModulesᵛ
  apply Pic.eq_iff_nonempty_iso.2
  exact ⟨fromSkeletonToSkeletonIso _ ≪≫
    (Scheme.Modules.pullback γ.hom).mapIso (Pic.ofIsInvertibleIso _) ≪≫ e ≪≫
    eqToIso (congrArg (fun L ↦ L.toModulesᵛ) hcomap) ≪≫ (Pic.ofIsInvertibleIso _).symm⟩

/-- Divisors pull back along an isomorphism by permuting their closed points. -/
def pullbackDivisorIso (γ : C ≅ C) : C.Divisor →+ C.Divisor :=
  Finsupp.mapDomain.addMonoidHom (imageClosedPoint γ.symm)

theorem pullbackDivisorIso_apply (γ : C ≅ C) (D : C.Divisor) (P : closedPoints C) :
    pullbackDivisorIso γ D P = D (imageClosedPoint γ P) := by
  have inv (e : C ≅ C) (Q : closedPoints C) : imageClosedPoint e.symm (imageClosedPoint e Q) = Q :=
    Subtype.ext (congrArg (fun f : C ⟶ C => f Q.val) e.hom_inv_id)
  let e : closedPoints C ≃ closedPoints C :=
    ⟨imageClosedPoint γ.symm, imageClosedPoint γ, inv γ.symm, inv γ⟩
  exact Finsupp.mapDomain_equiv_apply (f:=e) D P

/-- Integral divisor line bundles commute with pullback even when the scheme
automorphism acts nontrivially on the full field of constants. -/
theorem pullback_divisor_toPic (γ : C ≅ C) (D : C.Divisor) :
    (Pic.mapHom γ.hom).toAdditive (Divisor.toPic k C D) =
      Divisor.toPic k C (pullbackDivisorIso γ D) := by
  induction D using Finsupp.induction_linear with
  | zero =>
    simp only [map_zero]
  | add D E hD hE => simp only [map_add, hD, hE]
  | single P n =>
    have hP : imageClosedPoint γ (imageClosedPoint γ.symm P) = P := by
      apply Subtype.ext
      change γ.hom (γ.inv P.val) = P.val
      exact congrArg (fun f : C ⟶ C => f P.val) γ.inv_hom_id
    have h := pullback_point_pic (k:=k) γ (imageClosedPoint γ.symm P)
    rw [hP] at h
    change _ = Divisor.toPic k C (Finsupp.mapDomain (imageClosedPoint γ.symm) (Finsupp.single P n))
    rw [Finsupp.mapDomain_single, Divisor.toPic_single, Divisor.toPic_single, map_zsmul]
    exact congrArg (fun x : C.Pic => n • Additive.ofMul x) h

variable [IsIntegral C] [IsNoetherian C] [IsCurve (C ↘ Spec (.of k))] [IsProper (C ↘ Spec (.of k))]

/-- Naturality of the principal divisor for the function-field map of the
actual semilinear automorphism. -/
theorem pullback_principal_divisor (γ : C ≅ C) (b : Additive C.functionFieldˣ) :
    pullbackDivisorIso γ (C.div b) =
      C.div (Additive.ofMul (Units.map γ.hom.functionFieldIso.hom.hom.toMonoidHom b.toMul)) := by
  ext P
  rw [pullbackDivisorIso_apply, div_apply, div_apply]
  exact (Scheme.ord_functionFieldIso γ.hom P.1 (b.toMul : C.functionField)).symm

/-- Geometric Picard torsion attached to an unramified Kummer function is
semilinearly functorial, without any condition fixing the primitive roots. -/
theorem pullback_Kummer_picard (γ : C ≅ C) (m : ℕ) (hm : (m:k) ≠ 0)
    (f g : DivisorClasses.divisibleDivisor C.div m)
    (rel : g.1 = Additive.ofMul (Units.map γ.hom.functionFieldIso.hom.hom.toMonoidHom f.1.toMul)) :
    (Pic.mapHom γ.hom).toAdditive
        ((geometricUnramifiedPowersEquivPic C m hm) (QuotientAddGroup.mk' _ f)).1 =
      ((geometricUnramifiedPowersEquivPic C m hm) (QuotientAddGroup.mk' _ g)).1 := by
  obtain ⟨D,hd⟩ := (DivisorClasses.mem_divisibleDivisor C.div m f.1).1 f.2
  have hg : m • pullbackDivisorIso γ D = C.div g.1 := by
    rw [← map_nsmul, hd, pullback_principal_divisor, rel]
  rw [geometricKummerPic_divisor C m hm f D hd,
    geometricKummerPic_divisor C m hm g (pullbackDivisorIso γ D) hg, pullback_divisor_toPic]

end
end Fpt.MilneConstant.ShaExt
