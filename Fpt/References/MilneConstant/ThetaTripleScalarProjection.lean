import Mathlib.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback

/-! The projection between chosen triple overlaps after scalar base change. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits

universe u v
noncomputable section

variable {C : Type u} [Category.{v} C]
  {X Y X' Y' B B' : C}
  {f : X ⟶ Y} {f' : X' ⟶ Y'}
  (s : ChosenPullback f f) (s' : ChosenPullback f' f')
  (t : ChosenPullback₃ s s s) (t' : ChosenPullback₃ s' s' s')
  (a : X' ⟶ X) (b : Y' ⟶ Y) (w : a ≫ f = f' ≫ b)
  (δ : s'.pullback ⟶ s.pullback)
  (h₁ : s'.p₁ ≫ a = δ ≫ s.p₁) (h₂ : s'.p₂ ≫ a = δ ≫ s.p₂)
  (x : X ⟶ B) (x' : X' ⟶ B') (β : B' ⟶ B)
  (hx : IsPullback a x' x β)
  (hδ : IsPullback δ (s'.p₁ ≫ x') (s.p₁ ≫ x) β)

include w h₁ h₂ hx hδ in
/-- Cartesian scalar projections of a cover and its double overlap
induce a Cartesian projection of the chosen triple overlaps. -/
theorem exists_tripleScalarProjection :
    ∃ r : t'.pullback ⟶ t.pullback,
      IsPullback r (t'.p₁ ≫ x') (t.p₁ ≫ x) β ∧
      t'.p₁ ≫ a = r ≫ t.p₁ ∧ t'.p₂ ≫ a = r ≫ t.p₂ ∧
      t'.p₃ ≫ a = r ≫ t.p₃ ∧ t'.p ≫ b = r ≫ t.p := by
  have hD₁ : IsPullback s'.p₁ δ a s.p₁ := hδ.flip.of_right h₁ hx.flip
  have hT : IsPullback t'.p₁₂ (t'.p₂₃ ≫ δ) (δ ≫ s.p₂) s.p₁ := by
    rw [← h₂]
    exact t'.chosenPullback.isPullback.paste_vert hD₁
  let r := t.chosenPullback.isPullback.lift (t'.p₁₂ ≫ δ) (t'.p₂₃ ≫ δ)
    ((Category.assoc _ _ _).trans hT.w)
  have r₁₂ : r ≫ t.p₁₂ = t'.p₁₂ ≫ δ := t.chosenPullback.isPullback.lift_fst _ _ _
  have r₂₃ : r ≫ t.p₂₃ = t'.p₂₃ ≫ δ := t.chosenPullback.isPullback.lift_snd _ _ _
  have hT' : IsPullback t'.p₁₂ r δ t.p₁₂ := by
    have outer : IsPullback t'.p₁₂ (r ≫ t.p₂₃) (δ ≫ s.p₂) s.p₁ := by
      rw [r₂₃]
      exact hT
    exact outer.of_bot r₁₂.symm t.chosenPullback.isPullback
  have r₁ : t'.p₁ ≫ a = r ≫ t.p₁ := by
    rw [← t.p₁₂_p₁, ← Category.assoc, r₁₂, Category.assoc, ← h₁, ← Category.assoc,
      t'.p₁₂_p₁]
  have r₂ : t'.p₂ ≫ a = r ≫ t.p₂ := by
    rw [← t.p₁₂_p₂, ← Category.assoc, r₁₂, Category.assoc, ← h₂, ← Category.assoc,
      t'.p₁₂_p₂]
  have r₃ : t'.p₃ ≫ a = r ≫ t.p₃ := by
    rw [← t.p₂₃_p₃, ← Category.assoc, r₂₃, Category.assoc, ← h₂, ← Category.assoc,
      t'.p₂₃_p₃]
  have r₀ : t'.p ≫ b = r ≫ t.p := by
    rw [← t'.w₁, ← t.w₁, Category.assoc, ← w, ← Category.assoc, r₁, Category.assoc]
  refine ⟨r, ?_, r₁, r₂, r₃, r₀⟩
  simpa only [← Category.assoc, t.p₁₂_p₁, t'.p₁₂_p₁] using (hT'.paste_horiz hδ.flip).flip

end
end Fpt.MilneConstant
