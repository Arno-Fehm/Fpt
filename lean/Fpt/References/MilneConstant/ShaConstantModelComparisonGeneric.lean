import Nyll.AlgebraicCurves.Models.Construction.Basic
import Nyll.SchemeTheory.FunctionFields.GenericFieldSource

/-! The chosen arithmetic curve model has the specified function field,
viewed as an actual dominant generic source over the original constant field. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicCurve
noncomputable section
variable {k D : Type} [Field k] [Field D] [Algebra k D] (M : CurveModel k D)

/-- The generic morphism from the given arithmetic function field. -/
def arithmeticGenericSource : Spec (.of D) ⟶ M.C :=
  Spec.map (CommRingCat.ofHom M.ffEquiv.symm.toRingHom) ≫ M.C.fromSpecStalk (genericPoint M.C)

private instance genericSourceIso :
    IsIso (CommRingCat.ofHom M.ffEquiv.symm.toRingHom) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr M.ffEquiv.symm.bijective

instance : IsPreimmersion (arithmeticGenericSource M) := by
  unfold arithmeticGenericSource
  infer_instance

private theorem dominant_generic_stalk {X : Scheme} [IsIntegral X] : IsDominant (X.fromSpecStalk (genericPoint X)) := by
  rw [isDominant_iff,denseRange_iff_closure_range,← Set.univ_subset_iff]
  rw [← (show closure {genericPoint X} = Set.univ from genericPoint_spec X)]
  apply closure_mono
  exact Set.singleton_subset_iff.mpr ⟨_,Scheme.fromSpecStalk_closedPoint⟩

instance : IsDominant (arithmeticGenericSource M) := by
  letI := dominant_generic_stalk (X:=M.C)
  unfold arithmeticGenericSource
  infer_instance

theorem arithmeticGenericSource_comp :
    arithmeticGenericSource M ≫ M.toBase = Spec.map (CommRingCat.ofHom (algebraMap k D)) := by
  rw [arithmeticGenericSource,Category.assoc,fromSpecStalk_genericPoint_comp_base,← Spec.map_comp]
  congr 1
  ext x
  change M.ffEquiv.symm (baseToFunctionField M.toBase x) = algebraMap k D x
  rw [← M.ffEquiv_algebraMap,M.ffEquiv.symm_apply_apply]

end
end Fpt.MilneConstant.ShaTate
