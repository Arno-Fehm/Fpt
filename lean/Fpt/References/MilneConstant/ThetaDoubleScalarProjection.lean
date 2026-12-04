import Mathlib.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback

/-! The projection between chosen double overlaps after scalar base change. -/
namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits

universe u v
noncomputable section

/-- The two chosen double overlaps form a Cartesian scalar square when the
covering scheme and covering morphism are related by scalar base change. -/
theorem exists_doubleScalarProjection {C : Type u} [Category.{v} C]
    {X Y X' Y' B B' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (s : ChosenPullback f f) (s' : ChosenPullback f' f')
    (a : X' ⟶ X) (b : Y' ⟶ Y) (hf : IsPullback a f' f b)
    (x : X ⟶ B) (x' : X' ⟶ B') (β : B' ⟶ B) (hx : IsPullback a x' x β) :
    ∃ δ : s'.pullback ⟶ s.pullback,
      s'.p₁ ≫ a = δ ≫ s.p₁ ∧ s'.p₂ ≫ a = δ ≫ s.p₂ ∧
      IsPullback δ (s'.p₁ ≫ x') (s.p₁ ≫ x) β := by
  have eq : (s'.p₁ ≫ a) ≫ f = (s'.p₂ ≫ a) ≫ f := calc
    (s'.p₁ ≫ a) ≫ f = (s'.p₁ ≫ f') ≫ b := by simp only [Category.assoc, hf.w]
    _ = (s'.p₂ ≫ f') ≫ b := congrArg (· ≫ b) s'.condition
    _ = (s'.p₂ ≫ a) ≫ f := by simp only [Category.assoc, hf.w]
  let δ := s.isPullback.lift (s'.p₁ ≫ a) (s'.p₂ ≫ a) eq
  have h₁ : s'.p₁ ≫ a = δ ≫ s.p₁ := (s.isPullback.lift_fst _ _ _).symm
  have h₂ : s'.p₂ ≫ a = δ ≫ s.p₂ := (s.isPullback.lift_snd _ _ _).symm
  have outer : IsPullback s'.p₁ (δ ≫ s.p₂) (a ≫ f) f := by
    rw [← h₂, hf.w]
    exact s'.isPullback.paste_vert hf.flip
  exact ⟨δ, h₁, h₂, (outer.of_bot h₁ s.isPullback).flip.paste_vert hx⟩

end
end Fpt.MilneConstant
