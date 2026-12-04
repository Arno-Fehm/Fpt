import Fpt.References.MilneConstant.ShaConstantModelComparisonAction

/-! Comparison of the semilinear scheme action with the restriction of
an arithmetic Galois automorphism in the chosen separable closure. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve FunctionField
noncomputable section
set_option quotPrecheck false

section General
variable {c D S : Type} [Field c] [Field D] [Field S] [Algebra c D] [Algebra D S]
  [Algebra c S] [IsScalarTower c D S] {M₀ : CurveModel c D} {I : IntermediateField c S}
local notation "Δ" => IntermediateField.adjoin D (I : Set S)
local instance : Algebra I (Δ) := constantAlgebra (K:=D) I

/-- Two actions which agree on the constants agree throughout the
geometric compositum, since the descended action fixes D. -/
theorem ConstantModelDescent.action_eq_restriction (d : ConstantModelDescent M₀ I)
    (s : Gal(S/D)) (σ : I ≃ₐ[c] I) (hs : ∀ a : I, (σ a : S) = s (a:S)) (x : Δ) :
    ((d.fieldAction σ x : Δ) : S) = s (x:S) := by
  let f : Δ →ₐ[D] S := {
    toRingHom := (Δ).val.toRingHom.comp (d.fieldAction σ).toRingHom
    commutes' := fun a => congrArg (fun y : Δ => (y:S)) (d.action_arithmetic σ a) }
  let g := s.toAlgHom.comp (Δ).val
  have hg : f = g := by
    apply IntermediateField.adjoin_algHom_ext D
    intro x hx
    let c' : I := ⟨x,hx⟩
    exact (congrArg (fun y : Δ => (y:S)) (d.action_constants σ c')).trans (hs c')
  exact DFunLike.congr_fun hg x

end General

variable (k D : Type) [Field k] [Finite k] [Field D] [Algebra k D]
  [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
  [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
local notation "S" => SeparableClosure D
local notation "c₀" => algebraicClosure k D
local notation "I" => geometricConstantsOverFull k D
local instance : Normal (c₀) (I) := by rw [geometricConstantsOverFull_eq]; infer_instance

/-- Actual restriction of a Galois automorphism to the geometric
constants over the full field of constants of the arithmetic curve. -/
def geometricConstantRestriction (s : Gal(S/D)) : I ≃ₐ[c₀] I :=
  (s.restrictScalars (c₀)).restrictNormal (I)

theorem geometricConstantRestriction_coe (s : Gal(S/D)) (a : I) :
    ((geometricConstantRestriction k D s a : I) : S) = s (a:S) :=
  AlgEquiv.restrictNormal_commutes (s.restrictScalars (c₀)) (I) a

end
end Fpt.MilneConstant.ShaTate
