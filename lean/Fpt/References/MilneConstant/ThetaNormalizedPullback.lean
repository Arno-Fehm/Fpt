import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime

/-! Conjugating a pulled-back homomorphism by the comparison isomorphisms
respects identities, composition, and equality. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat Opposite

universe u v u' v'

variable {C : Type u} [Category.{v} C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
  {X₁ X₂ X₃ Y Z : C}
  {L₁ : F.obj (.mk (op X₁))} {L₂ : F.obj (.mk (op X₂))} {L₃ : F.obj (.mk (op X₃))}
  {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} {f₃ : Y ⟶ X₃}
  (j : Z ⟶ Y)
  (g₁ : Z ⟶ X₁) (g₂ : Z ⟶ X₂) (g₃ : Z ⟶ X₃)
  (h₁ : j ≫ f₁ = g₁) (h₂ : j ≫ f₂ = g₂) (h₃ : j ≫ f₃ = g₃)

/-- The comparison maps conjugate the identity to the identity. -/
theorem normalizedPullback_id :
    pullHom (F := F) (M₁ := L₁) (M₂ := L₁)
      (𝟙 ((F.map f₁.op.toLoc).toFunctor.obj L₁)) j g₁ g₁ h₁ h₁ = 𝟙 _ := by
  simp [pullHom, ← Cat.Hom₂.comp_app]

/-- The normalized pullback of a composite is the composite of the
normalized pullbacks. -/
theorem normalizedPullback_comp
    (a : (F.map f₁.op.toLoc).toFunctor.obj L₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj L₂)
    (b : (F.map f₂.op.toLoc).toFunctor.obj L₂ ⟶ (F.map f₃.op.toLoc).toFunctor.obj L₃) :
    pullHom (a ≫ b) j g₁ g₃ h₁ h₃ =
      pullHom a j g₁ g₂ h₁ h₂ ≫ pullHom b j g₂ g₃ h₂ h₃ := by
  simp [pullHom, Category.assoc, ← Cat.Hom₂.comp_app]

/-- Equality after normalized pullback implies equality after the
ordinary functorial pullback. -/
theorem pullback_map_eq_of_normalizedPullback_eq
    (a b : (F.map f₁.op.toLoc).toFunctor.obj L₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj L₂)
    (h : pullHom a j g₁ g₂ h₁ h₂ = pullHom b j g₁ g₂ h₁ h₂) :
    (F.map j.op.toLoc).toFunctor.map a = (F.map j.op.toLoc).toFunctor.map b := by
  rw [map_eq_pullHom a j g₁ g₂ h₁ h₂, map_eq_pullHom b j g₁ g₂ h₁ h₂, h]

end Fpt.MilneConstant
