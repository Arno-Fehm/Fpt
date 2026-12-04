import Fpt.References.MilneConstant.ShaDescendedJacobianTate
import Fpt.References.MilneConstant.ShaPicardLevel
import Fpt.References.MilneConstant.ShaConstantModelComparisonFrobenius

/-! The Jacobian of the actual arithmetic smooth proper curve and its integral
equivariant comparison with the geometric Picard group. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicCurve FunctionField AddCommGroup
set_option quotPrecheck false
variable (k D : Type) [Field k] [CharP k 3] [Finite k] [Field D] [Algebra k D]
  [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
  [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
local notation "S" => SeparableClosure D
local notation "κ" => separableClosure k S
local notation "c₀" => algebraicClosure k D
local notation "Δ" => geometricConstantExtension k D S
local instance arithmeticJacobianAlgebra : Algebra (κ) (Δ) := constantAlgebra (K:=D) (κ)
local instance arithmeticJacobianScalar : Algebra (c₀) (κ) := fullConstantsAlgebra k D
local instance arithmeticJacobianClosed : IsAlgClosed (κ) := IsAlgClosure.isAlgClosed (R:=k) (K:=(κ))
local notation "M" => geometricCurveModel k D
local notation "M₀" => arithmeticFullConstantModel k D
local instance arithmeticJacobianBase : (M₀).C.Over (Spec (.of (c₀))) := ⟨(M₀).toBase⟩
local instance arithmeticJacobianBaseSmooth :
    SmoothOfRelativeDimension 1 ((M₀).C ↘ Spec (.of (c₀))) :=
  inferInstanceAs (SmoothOfRelativeDimension 1 (M₀).toBase)
local instance arithmeticJacobianBaseProper : IsProper ((M₀).C ↘ Spec (.of (c₀))) :=
  inferInstanceAs (IsProper (M₀).toBase)
attribute [local instance] geometricModelOver geometricModelIsCurve geometricModelSmooth geometricModelProper geometricModelNoetherian

/-- The Jacobian lies over the actual full finite field of constants of the
arithmetic function field. The geometric comparison intertwines its Galois
action with pullback by the specific automorphism of the chosen model.
The same comparison specifies the line bundle of each geometric point. -/
theorem exists_arithmeticJacobian_normalized :
    ∃ (J : Over (Spec (.of (c₀)))) (_ : CommGrpObj J)
      (r : (picardFunctorDegree (M₀).toBase 0).obj.RepresentableBy J),
      IsProper J.hom ∧ SmoothOfRelativeDimension (Scheme.arithmeticGenus (c₀) (M₀).C) J.hom ∧
      GeometricallyIntegral J.hom ∧ IsPicardZeroMul _ r ∧
      ∃ e : picardZero (κ) (M).C ≃*
          (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (c₀) (κ)))) ⟶ J),
        ∃ _ : ShaExt.DescendedJacobianNormalization (k := (c₀)) (K := (κ))
          (geometricModelProjection k D)
          (geometricModel_isPullback k D) r e,
        ∀ (σ : (κ) ≃ₐ[c₀] (κ)) (t : tateModule 2 (Additive (M).C.Pic)) n,
          ((ShaExt.geometricPicardTateEquiv (M).C e
            (tateModule.map (Pic.mapHom (geometricModelAction k D σ).hom).toAdditive t)).1 n).toMul =
              specAlgEquivOver σ ≫ ((ShaExt.geometricPicardTateEquiv (M).C e t).1 n).toMul := by
  let : Finite (c₀) := finite_fullConstants k D
  let : Module.IsTorsionFree (c₀) (κ) := fullConstants_torsionFree k D
  let : IsAlgClosure (c₀) (κ) := fullConstants_isAlgClosure k D
  let : IsSepClosure (c₀) (κ) := IsSepClosure.of_isAlgClosure_of_perfectField (c₀) (κ)
  let : GeometricallyIntegral ((M₀).C ↘ Spec (.of (c₀))) := arithmeticModel_geometricallyIntegral k D
  obtain ⟨J,gJ,r,hP,hS,hG,hr,e,normalized,h⟩ := ShaExt.exists_equivariant_jacobian_tate_normalized
    (k:=(c₀)) (K:=(κ)) (κ) (M₀).C (geometricModelProjection k D)
    (geometricModel_isPullback k D)
  refine ⟨J,gJ,r,hP,hS,hG,hr,e,normalized,fun σ => ?_⟩
  obtain ⟨γ,hp,hbase,he⟩ := h σ
  rwa [geometricModelAction_unique k D σ γ hp hbase] at he

/-- The arithmetic Jacobian and its equivariant Tate comparison. -/
theorem exists_arithmeticJacobian :
    ∃ (J : Over (Spec (.of (c₀)))) (_ : CommGrpObj J)
      (r : (picardFunctorDegree (M₀).toBase 0).obj.RepresentableBy J),
      IsProper J.hom ∧ SmoothOfRelativeDimension (Scheme.arithmeticGenus (c₀) (M₀).C) J.hom ∧
      GeometricallyIntegral J.hom ∧ IsPicardZeroMul _ r ∧
      ∃ e : picardZero (κ) (M).C ≃*
          (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (c₀) (κ)))) ⟶ J),
        ∀ (σ : (κ) ≃ₐ[c₀] (κ)) (t : tateModule 2 (Additive (M).C.Pic)) n,
          ((ShaExt.geometricPicardTateEquiv (M).C e
            (tateModule.map (Pic.mapHom (geometricModelAction k D σ).hom).toAdditive t)).1 n).toMul =
              specAlgEquivOver σ ≫ ((ShaExt.geometricPicardTateEquiv (M).C e t).1 n).toMul := by
  obtain ⟨J,gJ,r,hP,hS,hG,hr,e,_,action⟩ := exists_arithmeticJacobian_normalized k D
  exact ⟨J,gJ,r,hP,hS,hG,hr,e,action⟩

end
end Fpt.MilneConstant.ShaTate
