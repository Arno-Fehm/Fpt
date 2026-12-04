import Fpt.References.MilneConstant.ConstantMaps
import Fpt.References.MilneConstant.ShaConstantModelComparisonGeneric
import WeilConjectures.AlgebraicGeometry.Curve.CoherentSheaf

/-! A rational point of a proper target over a named model function field
extends uniquely to a morphism on the model. The restriction here uses
the actual field in a finite stage of the constant tower. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicCurve
noncomputable section
variable {k D : Type} [Field k] [Field D] [Algebra k D] (M : CurveModel k D)
  {Y : Scheme.{0}} (f : Y ⟶ Spec (.of k)) [IsProper f]

/-- Every prescribed generic section of a proper target has a unique
extension to the arithmetic curve model. -/
theorem existsUnique_extend_modelSection (P : Spec (.of D) ⟶ Y)
    (overBase : P ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k D))) :
    ∃! q : M.C ⟶ Y, q ≫ f = M.toBase ∧ arithmeticGenericSource M ≫ q = P := by
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : IsRegular M.C := IsRegular.of_smooth M.toBase
  let j := Spec.map (CommRingCat.ofHom M.ffEquiv.symm.toRingHom)
  have : IsIso (CommRingCat.ofHom M.ffEquiv.symm.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr M.ffEquiv.symm.bijective
  have : IsIso j := by
    change IsIso (Scheme.Spec.map (CommRingCat.ofHom M.ffEquiv.symm.toRingHom).op)
    infer_instance
  have jg : j ≫ M.C.fromSpecFunctionField = arithmeticGenericSource M := rfl
  let p : Spec M.C.functionField ⟶ Y := inv j ≫ P
  have hp : p ≫ f = M.C.fromSpecFunctionField ≫ M.toBase := by
    rw [← cancel_epi j, ← Category.assoc j M.C.fromSpecFunctionField, jg, arithmeticGenericSource_comp]
    simpa [p,← Category.assoc] using overBase
  let X := Over.mk M.toBase
  let T := Over.mk f
  have : IsIntegral X.left := (inferInstance : IsIntegral M.C)
  have : IsProper T.hom := (inferInstance : IsProper f)
  let ζ : ConstantMaps.generic X ⟶ T := Over.homMk p hp
  obtain ⟨q,hq⟩ := ConstantMaps.genericPoint_surjective (X:=X) T
    (Scheme.valuationRing_stalk_of_smoothOfRelativeDimension_one M.toBase) ζ
  have gen : M.C.fromSpecFunctionField ≫ q.left = p := congrArg CommaMorphism.left hq
  have aq : arithmeticGenericSource M ≫ q.left = P := by
    rw [← jg,Category.assoc,gen]
    simp [p]
  exact ⟨q.left,⟨q.w,aq⟩,fun q' hq' => ext_of_isDominant_of_isSeparated f (hq'.1.trans q.w.symm)
    (arithmeticGenericSource M) (hq'.2.trans aq.symm)⟩

end
end Fpt.MilneConstant.ShaTate
