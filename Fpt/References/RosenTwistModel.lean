import Fpt.References.RosenAffineModel
import Fpt.References.RosenAffineScheme
import Fpt.References.RosenConstantExtension
import Fpt.References.RosenFiniteFieldTwist
import Fpt.References.RosenTwistDescent
import Mathlib.RingTheory.KrullDimension.PID

/-! Construction of a fixed affine model realizing the Frobenius
condition at rational points in an arithmetic progression. -/
namespace Fpt.Rosen
noncomputable section
open Polynomial
open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

universe u v

variable {k : Type} [Field k] [Finite k] {L : Type u} [Field L]
  [Algebra (RatFunc k) L] [Algebra (Polynomial k) L]
  [IsScalarTower (Polynomial k) (RatFunc k) L] [FunctionField k L]
  [IsGalois (RatFunc k) L] [Algebra k L] [IsScalarTower k (RatFunc k) L]

set_option maxHeartbeats 800000 in
/-- One affine curve over finite constants supplies the points for
all degrees in the progression giving the prescribed Frobenius. -/
theorem exists_affine_twist_model (σ : Gal(L/RatFunc k)) :
    ∃ (E : Type) (_ : Field E) (_ : Finite E) (_ : Algebra k E)
      (A : Type u) (_ : CommRing A) (_ : Algebra E A),
      IsDomain A ∧ Algebra.FiniteType E A ∧ ringKrullDim A = 1 ∧
      (∀ (Ω : Type v) [Field Ω] [Algebra E Ω], IsDomain (A ⊗[E] Ω)) ∧
      ∀ (E' : Type) [Field E'] [Finite E'] [Algebra k E'] [Algebra E E'] [IsScalarTower k E E'],
        (∃ s, Module.finrank E E' = 1 + orderOf σ*s) →
        ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : Algebra E' Ω) (_ : IsScalarTower k E' Ω),
          Nonempty ((A →ₐ[E] E') ↪ IntegralTwistedPoint k L E' Ω σ) := by
  classical
  let C₀ := algebraicClosure k L
  let B := IntegralModel k L
  let : Finite C₀ := finite_full_constants k L
  let : IsScalarTower k (Polynomial k) L := constants_tower k L
  let : Algebra C₀ B := (constantToIntegral k L).toAlgebra
  let : Algebra k B := ((algebraMap (Polynomial k) B).comp C).toAlgebra
  let : IsScalarTower k (Polynomial k) B := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower k C₀ B := IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext
    intro x
    apply Subtype.ext
    exact (IsScalarTower.algebraMap_apply k (Polynomial k) L x).symm)
  obtain ⟨E, F, _, _, _, _, _, _, _, _, degree, j, action⟩ := exists_twist_constant_fields σ
  let : Algebra C₀ F := j.toAlgebra
  let : IsScalarTower k C₀ F := IsScalarTower.of_algebraMap_eq' (RingHom.ext
    fun x => (j.commutes x).symm)
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  let : IsSplittingField E F (X^Fintype.card F - X) := FiniteField.isSplittingField_sub F E
  let : IsGalois E F := inferInstance
  let D := F ⊗[C₀] B
  let τ := FiniteField.frobeniusAlgEquivOfAlgebraic E F
  let c := (σ.restrictScalars k).algebraicClosure.toRingEquiv
  let b := integralAction k L σ
  have hF : τ.toRingHom.comp (algebraMap C₀ F) = (algebraMap C₀ F).comp c.toRingHom := by
    apply RingHom.ext
    intro x
    change (j x)^Fintype.card E = j ((σ.restrictScalars k).algebraicClosure x)
    rw [← Nat.card_eq_fintype_card]
    exact (action x).symm
  have hB : b.toRingHom.comp (algebraMap C₀ B) = (algebraMap C₀ B).comp c.toRingHom := by
    apply RingHom.ext
    intro x
    apply Subtype.ext
    exact algebraMap_galRestrict_apply (Polynomial k) σ (constantToIntegral k L x)
  have gen (g : Gal(F/E)) : g ∈ Subgroup.zpowers τ := by
    obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow E F).surjective g
    exact Subgroup.mem_zpowers_iff.mpr ⟨n.val, by simpa using hn⟩
  have period : b.toRingEquiv^orderOf τ = 1 := by
    rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, degree]
    let toRing : (B ≃ₐ[Polynomial k] B) →* RingAut B :=
      ⟨⟨AlgEquiv.toRingEquiv, rfl⟩, fun _ _ => rfl⟩
    let ρ := toRing.comp ((galRestrict (Polynomial k) (RatFunc k) L B).toMonoidHom)
    change (ρ σ)^orderOf σ = 1
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  obtain ⟨act, equivariance, semi⟩ := exists_tensorDescentAction τ c b.toRingEquiv hF hB gen period
  let A := fixedAlgebra act
  let : IsDomain D := by
    let : IsDomain (B ⊗[C₀] F) := isDomain_affine_constant_tensor (integralModelInclusion k L)
      Subtype.val_injective (fullConstants_closed k L)
    exact (Algebra.TensorProduct.comm C₀ F B).toRingEquiv.toMulEquiv.isDomain _
  let : IsDomain A := Subtype.val_injective.isDomain A.val
  let : Algebra.FiniteType k B := Algebra.FiniteType.trans
    (S := Polynomial k) (inferInstance : Algebra.FiniteType k (Polynomial k)) inferInstance
  let : Algebra.FiniteType C₀ B := Algebra.FiniteType.of_restrictScalars_finiteType k C₀ B
  let : Algebra.FiniteType E D := Algebra.FiniteType.trans
    (S := F) (inferInstance : Algebra.FiniteType E F) inferInstance
  have finiteType : Algebra.FiniteType E A := fixedAlgebra_finiteType act semi
  have dimB : ringKrullDim B = 1 :=
    (ringKrullDim_eq_one_iff_of_integral_injective (algebraMap (Polynomial k) B)
      (FunctionField.ringOfIntegers.algebraMap_injective k L) Algebra.IsIntegral.isIntegral).mp
      (IsPrincipalIdealRing.ringKrullDim_eq_one (Polynomial k) (Polynomial.not_isField k))
  have dimD : ringKrullDim D = 1 := by
    let e := Algebra.TensorProduct.comm C₀ F B
    let eB : D ≃ₐ[B] (B ⊗[C₀] F) := AlgEquiv.ofRingEquiv
      (f := e.toRingEquiv) (fun x => by
        change e (1 ⊗ₜ[C₀] x) = x ⊗ₜ[C₀] (1 : F)
        exact Algebra.TensorProduct.comm_tmul C₀ 1 x)
    let : Module.Finite B D := Module.Finite.of_surjective eB.symm.toLinearMap eB.symm.surjective
    let : Module.Free C₀ B := Module.Free.of_divisionRing C₀ B
    let : Module.Flat C₀ B := Module.Flat.of_free
    exact (ringKrullDim_eq_one_iff_of_integral_injective (algebraMap B D)
      (Algebra.TensorProduct.includeRight_injective (R := C₀) (A := F) (B := B)
        (algebraMap C₀ F).injective)
      Algebra.IsIntegral.isIntegral).mp dimB
  have dimA : ringKrullDim A = 1 := by
    let : Module.Finite A D := fixedAlgebra_moduleFinite act semi
    exact (ringKrullDim_eq_one_iff_of_integral_injective (algebraMap A D)
      Subtype.val_injective Algebra.IsIntegral.isIntegral).mpr dimD
  refine ⟨E, inferInstance, inferInstance, inferInstance, A, inferInstance, inferInstance,
    inferInstance, finiteType, dimA, ?_, ?_⟩
  · intro Ω _ _
    let S := AlgebraicClosure Ω
    let f : F →ₐ[E] S := IsAlgClosed.lift
    let : Algebra F S := f.toAlgebra
    let : IsScalarTower E F S := IsScalarTower.of_algebraMap_eq' (RingHom.ext
      fun x => (f.commutes x).symm)
    let : Algebra C₀ S := ((algebraMap F S).comp (algebraMap C₀ F)).toAlgebra
    let : IsScalarTower C₀ F S := IsScalarTower.of_algebraMap_eq' rfl
    let e : A ⊗[E] S ≃+* B ⊗[C₀] S := (Algebra.TensorProduct.comm E A S).toRingEquiv.trans
      (((fixedAlgebraChangeConstants act semi S).trans
        (Algebra.TensorProduct.cancelBaseChange C₀ F S S B)).toRingEquiv.trans
          (Algebra.TensorProduct.comm C₀ S B).toRingEquiv)
    let : IsDomain (B ⊗[C₀] S) := isDomain_affine_constant_tensor (integralModelInclusion k L)
      Subtype.val_injective (fullConstants_closed k L)
    let : IsDomain (A ⊗[E] S) := e.toMulEquiv.isDomain _
    let i := IsScalarTower.toAlgHom E Ω S
    let m := Algebra.TensorProduct.map (AlgHom.id E A) i
    let : Module.Free E A := Module.Free.of_divisionRing E A
    let : Module.Flat E A := Module.Flat.of_free
    have injective : Function.Injective m :=
      Module.Flat.lTensor_preserves_injective_linearMap i.toLinearMap i.injective
    exact injective.isDomain m
  · intro E' _ _ _ _ _ h
    obtain ⟨s, hs⟩ := h
    let Ω := AlgebraicClosure E
    let f : F →ₐ[E] Ω := IsAlgClosed.lift
    let g : E' →ₐ[E] Ω := IsAlgClosed.lift
    let : Algebra F Ω := f.toAlgebra
    let : Algebra E' Ω := g.toAlgebra
    let : IsScalarTower E F Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext
      fun x => (f.commutes x).symm)
    let : IsScalarTower E E' Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext
      fun x => (g.commutes x).symm)
    let : IsScalarTower k F Ω := IsScalarTower.to₁₃₄ k E F Ω
    let : IsScalarTower k E' Ω := IsScalarTower.to₁₃₄ k E E' Ω
    have frob (t : F) : algebraMap F Ω (τ t) = (algebraMap F Ω t)^Nat.card E' := by
      rw [← map_pow]
      congr 1
      change t^Fintype.card E = t^Nat.card E'
      rw [← Nat.card_eq_fintype_card]
      exact pow_card_progression s (degree.symm ▸ hs) t
    exact ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance,
      ⟨tensorTwistEvaluationEmbedding act semi b τ equivariance frob⟩⟩

end
end Fpt.Rosen
