import Fpt.References.MilneConstant.ShaConstantModelComparisonData
import Nyll.AlgebraicCurves.Models.ConstantExtension.SemilinearAction
import Nyll.AlgebraicCurves.Geometry.Schemes.BaseChange.GenericPointMemPreimageCompPullbackFst

/-! The coefficient action on the descended curve fixes each original
arithmetic rational function. Its action on the geometric function field is
therefore determined by its restriction to the geometric constants. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open FunctionField AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups
noncomputable section
set_option quotPrecheck false
variable {c D S : Type} [Field c] [Field D] [Field S] [Algebra c D] [Algebra D S]
  [Algebra c S] [IsScalarTower c D S] {M₀ : CurveModel c D} {I : IntermediateField c S}
local notation "Δ" => IntermediateField.adjoin D (I : Set S)
local instance : Algebra I (Δ) := constantAlgebra (K:=D) I
variable (d : ConstantModelDescent M₀ I)
local notation "M" => d.model

def ConstantModelDescent.schemeAction (σ : I ≃ₐ[c] I) : (M).C ≅ (M).C :=
  (M).coefficientIso M₀.toBase d.baseChange σ

def ConstantModelDescent.fieldAction (σ : I ≃ₐ[c] I) : Δ ≃+* Δ :=
  SemilinearAut.toRingAut ((M).constantSemilinearAction M₀.toBase d.baseChange d.overConstants σ)

theorem ConstantModelDescent.action_projection (σ : I ≃ₐ[c] I) :
    (d.schemeAction σ).hom ≫ d.projection = d.projection :=
  (M).coefficientIso_fst M₀.toBase d.baseChange σ

theorem ConstantModelDescent.action_constants (σ : I ≃ₐ[c] I) (a : I) :
    d.fieldAction σ (algebraMap I (Δ) a) = algebraMap I (Δ) (σ a) :=
  SemilinearAut.commutes ((M).constantSemilinearAction M₀.toBase d.baseChange d.overConstants σ) a

private def pullGerm {X Y : Scheme} [IsIntegral Y] (p : Y ⟶ X) (U : X.Opens)
    (a : Γ(X,U)) (h : Nonempty (p ⁻¹ᵁ U)) : Y.functionField :=
  Y.germToFunctionField (p ⁻¹ᵁ U) ((p.app U).hom a)

theorem ConstantModelDescent.action_arithmetic (σ : I ≃ₐ[c] I) (a : D) :
    d.fieldAction σ (algebraMap D (Δ) a) = algebraMap D (Δ) a := by
  let e := genericFieldSourceRingEquiv (arithmeticGenericSource M₀)
  let θ := d.schemeAction σ
  obtain ⟨U,hU,f,hf⟩ := M₀.C.presheaf.exists_germ_eq (e.symm a)
  letI : Nonempty U := ⟨⟨genericPoint M₀.C,hU⟩⟩
  have he : e (M₀.C.germToFunctionField U f) = a :=
    (congrArg e hf).trans (e.apply_symm_apply a)
  letI h : Nonempty (d.projection ⁻¹ᵁ U) := ⟨⟨genericPoint (M).C,
    genericPoint_mem_preimage_comp_pullback_fst_of_injective_algebraMap
      (algebraMap c I).injective M₀.toBase d.baseChange.hom U ⟨genericPoint M₀.C,hU⟩⟩⟩
  have fixed : θ.hom ≫ d.projection = d.projection := d.action_projection σ
  letI h' : Nonempty (θ.hom ⁻¹ᵁ (d.projection ⁻¹ᵁ U)) := by
    change Nonempty ((θ.hom ≫ d.projection) ⁻¹ᵁ U)
    rw [fixed]; exact h
  have same {p q : (M).C ⟶ M₀.C} (hh : p=q) (l : Nonempty (p ⁻¹ᵁ U)) (r : Nonempty (q ⁻¹ᵁ U)) :
      pullGerm p U f l = pullGerm q U f r := by subst q; rfl
  letI : Nonempty ((d.baseChange.hom ≫ pullback.fst M₀.toBase (specMap c I)) ⁻¹ᵁ U) := h
  letI : Nonempty (((M).coefficientIso M₀.toBase d.baseChange σ).hom ⁻¹ᵁ (d.projection ⁻¹ᵁ U)) := h'
  have orig : (M).ffEquiv.symm (pullGerm d.projection U f h) = algebraMap D (Δ) a :=
    (d.arithmeticGerm U f).trans (congrArg (algebraMap D (Δ)) he)
  have act := (M).constantSemilinearAction_germ M₀.toBase d.baseChange d.overConstants σ
    (d.projection ⁻¹ᵁ U) ((d.projection.app U).hom f)
  exact (congrArg (d.fieldAction σ) orig).symm.trans <| act.trans <|
    (congrArg (M).ffEquiv.symm (same fixed h' h)).trans orig

end
end Fpt.MilneConstant.ShaTate
