import Fpt.References.MilneConstant.ShaIdealSheafComparison
import Fpt.References.MilneConstant.ShaLineBundleGroupComparison
import TauCeti.AlgebraicGeometry.RationalPoint.IdealSheaf
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.TensorProduct
import WeilConjectures.AlgebraicGeometry.Curve.Picard

/-! A rational section defines the same divisor class whether one uses
the rational-function sheaf or the dual of the point's vanishing ideal. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry.Scheme.Modules
noncomputable section

private theorem sectionKernel_eq_vanishingIdeal {k : Type} [Field k] {X : Scheme.{0}}
    (s : Spec (.of k) ⟶ X) (x : CodimensionOnePoint X) (P : closedPoints X)
    (hx : (x : X) = s (IsLocalRing.closedPoint k)) (hP : P.val = x.val) :
    s.ker = IdealSheafData.vanishingIdeal ⟨{P.val},P.property⟩ := by
  have hr : Set.range s = {P.val} := by
    exact Set.range_eq_singleton fun z =>
      (congrArg s (Subsingleton.elim z (IsLocalRing.closedPoint k))).trans (hP.trans hx).symm
  rw [s.ker_eq_vanishingIdeal]
  congr 1
  apply TopologicalSpace.Closeds.ext
  change closure (Set.range s) = {P.val}
  rw [hr, P.property.closure_eq]

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X] [IsNoetherian X]
    [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]
    (hX : ∀ x : X, Order.coheight x ≤ 1)

def divisorialPicardMap : SchemeWeilDivisor X →+ Additive X.Pic where
  toFun D := Additive.ofMul (lineBundleClassToPic (SchemeWeilDivisor.toLineBundleClass hX D))
  map_zero' := by
    change lineBundleClassMulEquivPic (SchemeWeilDivisor.toLineBundleClass hX 0) = 1
    rw [SchemeWeilDivisor.toLineBundleClass_zero,map_one]
  map_add' D F := by
    change lineBundleClassMulEquivPic (SchemeWeilDivisor.toLineBundleClass hX (D + F)) = _
    rw [SchemeWeilDivisor.toLineBundleClass_add,map_mul]
    rfl

variable [X.Over (Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    (s : Spec (.of k) ⟶ X) [IsClosedImmersion s] (x : CodimensionOnePoint X)
    (P : closedPoints X) (hx : (x : X) = s (IsLocalRing.closedPoint k)) (hP : P.val = x.val)

include hx hP in
theorem divisorialPicardMap_ofPoint :
    divisorialPicardMap hX (WeilDivisor.ofPoint x) = Additive.ofMul (Pic.ofClosedPoint k P) := by
  let J := IdealSheafData.vanishingIdeal ⟨{P.val},P.property⟩
  have hI := isInvertible_vanishingIdeal_of_isClosed (X ↘ Spec (.of k)) P.property
  have : Modules.IsInvertible J.toModules := hI.isInvertible_toModules
  let D := -WeilDivisor.ofPoint x
  have kernelEq : s.ker = J := sectionKernel_eq_vanishingIdeal s x P hx hP
  let e : (SchemeWeilDivisor.toInvertibleSheaf hX D).obj ≅ J.toModules :=
    eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj hX D) ≪≫
      (s.kerSheafIsoNegPoint hx hX).symm ≪≫
      eqToIso (congrArg (fun I : X.IdealSheafData => I.sheaf) kernelEq) ≪≫
      (idealSheafComparison J).symm
  have negative : divisorialPicardMap hX D = Additive.ofMul (Pic.ofIsInvertible J.toModules) := by
    apply congrArg Additive.ofMul
    apply Pic.ext
    exact (lineBundleClassToPic_mk (SchemeWeilDivisor.toInvertibleSheaf hX D)).trans
      (toSkeleton_eq_toSkeleton_iff.mpr ⟨e⟩)
  change divisorialPicardMap hX (-WeilDivisor.ofPoint x) = _ at negative
  rw [map_neg] at negative
  have cls : Pic.ofClosedPoint k P = (Pic.ofIsInvertible J.toModules)⁻¹ :=
    Pic.ofIsInvertible_dual J.toModules
  rw [cls, ofMul_inv]
  simpa only [neg_neg] using congrArg (fun z : Additive X.Pic => -z) negative

end
end Fpt.MilneConstant.ShaTate
