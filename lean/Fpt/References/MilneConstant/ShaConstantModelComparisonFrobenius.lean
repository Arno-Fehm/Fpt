import Fpt.References.MilneConstant.ShaGeometricModelBase
import Fpt.References.MilneConstant.ShaConstantModelComparisonGalois

/-! The projection of the geometric Kummer model to its finite-constant
model and the pullback of its arithmetic Frobenius on rational functions. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve FunctionField
noncomputable section
set_option quotPrecheck false
variable (k D : Type) [Field k] [Finite k] [Field D] [Algebra k D]
  [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
  [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
local notation "S" => SeparableClosure D
local notation "κ" => separableClosure k S
local notation "Δ" => geometricConstantExtension k D S
local notation "c₀" => algebraicClosure k D
local notation "M₀" => arithmeticFullConstantModel k D
local notation "M" => geometricCurveModel k D
local notation "desc" => arithmeticModelDescent k D
local instance frobeniusFullConstants : Algebra (c₀) (κ) := fullConstantsAlgebra k D
local instance frobeniusFunctionConstants : Algebra (κ) (Δ) := constantAlgebra (K:=D) (κ)

private theorem fieldExtensionTorsionFree (R A : Type) [Field R] [Field A] [Algebra R A] :
    Module.IsTorsionFree R A := inferInstance

/-- Torsion freeness for the concrete full-constant-field inclusion. -/
theorem fullConstants_torsionFree : Module.IsTorsionFree (c₀) (κ) := fieldExtensionTorsionFree (c₀) (κ)
attribute [local instance] fullConstants_torsionFree

private theorem closure_of_intermediate_eq {R A : Type} [Field R] [Finite R] [Field A]
    [IsSepClosed A] [Algebra R A] (I : IntermediateField R A) (h : I = separableClosure R A) :
    IsAlgClosure R I := by
  subst I
  infer_instance

theorem fullConstants_isAlgClosure : IsAlgClosure (c₀) (κ) := by
  have : Finite (c₀) := finite_fullConstants k D
  exact closure_of_intermediate_eq (geometricConstantsOverFull k D) (geometricConstantsOverFull_eq k D)

/-- The projection of the curve used in geometric monodromy to the
arithmetic compactification over the full field of constants. -/
def geometricModelProjection : (M).C ⟶ (M₀).C := (desc).projection

theorem geometricModel_isPullback : IsPullback (geometricModelProjection k D)
    (M).toBase (M₀).toBase (Spec.map (CommRingCat.ofHom (algebraMap (c₀) (κ)))) :=
  (desc).isPullback

/-- The unique coefficient automorphism lifting σ and fixing the arithmetic model. -/
def geometricModelAction (σ : (κ) ≃ₐ[c₀] (κ)) : (M).C ≅ (M).C := (desc).schemeAction σ

theorem geometricModelAction_projection (σ : (κ) ≃ₐ[c₀] (κ)) :
    (geometricModelAction k D σ).hom ≫ geometricModelProjection k D = geometricModelProjection k D :=
  (desc).action_projection σ

theorem geometricModelAction_base (σ : (κ) ≃ₐ[c₀] (κ)) :
    (geometricModelAction k D σ).hom ≫ (M).toBase = (M).toBase ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) :=
  (M).coefficientIso_base (M₀).toBase (desc).baseChange (desc).overConstants σ

theorem geometricModelAction_unique (σ : (κ) ≃ₐ[c₀] (κ)) (γ : (M).C ⟶ (M).C)
    (arithmetic : γ ≫ geometricModelProjection k D = geometricModelProjection k D)
    (constants : γ ≫ (M).toBase = (M).toBase ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)) :
    γ = (geometricModelAction k D σ).hom :=
  (geometricModel_isPullback k D).hom_ext (arithmetic.trans (geometricModelAction_projection k D σ).symm)
    (constants.trans (geometricModelAction_base k D σ).symm)

/-- The field automorphism of the scheme is literally the restriction of s
to the constant compositum in the arithmetic separable closure. -/
theorem geometricModelAction_functionField (s : Gal(S/D)) (x : Δ) :
    (((M).functionFieldAut (geometricModelAction k D (geometricConstantRestriction k D s)) x : Δ) : S) =
      s (x:S) :=
  (desc).action_eq_restriction s (geometricConstantRestriction k D s) (geometricConstantRestriction_coe k D s) x

end
end Fpt.MilneConstant.ShaTate
