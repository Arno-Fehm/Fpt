import Fpt.References.MilneConstant.ThetaRelativeOverlapTransition

/-! Comparing the two Čech equations after changing the covering scheme. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.DescentData' CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open Opposite

universe u v u' v'
noncomputable section
set_option quotPrecheck false

private theorem conjugated_id {C : Type*} [Category C] {X Y : C}
    (e : X ≅ Y) (a : X ⟶ X) (h : e.inv ≫ a ≫ e.hom = 𝟙 Y) : a = 𝟙 X := by
  have h' := congrArg (fun c => e.hom ≫ c ≫ e.inv) h
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.id_comp,
    Category.comp_id] using h'

private theorem conjugated_comp {C : Type*} [Category C] {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
    (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) (e₃ : X₃ ≅ Y₃)
    (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃) (c : X₁ ⟶ X₃)
    (h : (e₁.inv ≫ a ≫ e₂.hom) ≫ (e₂.inv ≫ b ≫ e₃.hom) =
      e₁.inv ≫ c ≫ e₃.hom) : a ≫ b = c := by
  have h' := congrArg (fun d => e₁.hom ≫ d ≫ e₃.inv) h
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.id_comp,
    Category.comp_id] using h'

variable {C : Type u} [Category.{v} C]
  (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'})
  {X Y X' Y' : C}
  (f : X ⟶ Y) (f' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
  (square : a ≫ f = f' ≫ b)
  (s : ChosenPullback f f) (s' : ChosenPullback f' f')
  (t : ChosenPullback₃ s s s) (t' : ChosenPullback₃ s' s' s')
  (L : F.obj (.mk (op X)))
  (e : (F.map s.p₁.op.toLoc).toFunctor.obj L ⟶ (F.map s.p₂.op.toLoc).toFunctor.obj L)

local notation "L'" => (F.map a.op.toLoc).toFunctor.obj L
local notation "transition[" k "," d "," M "," h ";" w "," j "," l ";" hj "," hl "]" =>
  pullHom' (F := F) (f := fun _ : Unit => k) (sq := fun _ _ => d)
    (obj := fun _ => M) (obj' := fun _ => M) (fun _ _ => h)
    w (i₁ := ()) (i₂ := ()) j l hj hl
local notation "overlap[" w "," j "," l ";" hj "," hl "]" =>
  transition[f, s, L, e; w, j, l; hj, hl]
local notation "restricted[" r "," j "," l ";" hj "," hl "]" =>
  overlap[r ≫ t.p, r ≫ j, r ≫ l;
    (Category.assoc _ _ _).trans (congrArg (r ≫ ·) hj),
    (Category.assoc _ _ _).trans (congrArg (r ≫ ·) hl)]

set_option backward.isDefEq.respectTransparency false in
theorem normalized_laws_of_geometric
    (r : t'.pullback ⟶ t.pullback)
    (r₁ : t'.p₁ ≫ a = r ≫ t.p₁) (r₂ : t'.p₂ ≫ a = r ≫ t.p₂)
    (r₃ : t'.p₃ ≫ a = r ≫ t.p₃) (r₀ : t'.p ≫ b = r ≫ t.p)
    (e' : (F.map s'.p₁.op.toLoc).toFunctor.obj L' ⟶ (F.map s'.p₂.op.toLoc).toFunctor.obj L')
    (he : e' = relativeOverlapTransition F f f' a b square s L e s'.p s'.p₁ s'.p₂ s'.hp₁ s'.hp₂)
    (identity : transition[f', s', L', e'; f', 𝟙 X', 𝟙 X'; Category.id_comp f', Category.id_comp f'] = 𝟙 _)
    (compose : transition[f', s', L', e'; t'.p, t'.p₁, t'.p₂; t'.w₁, t'.w₂] ≫
      transition[f', s', L', e'; t'.p, t'.p₂, t'.p₃; t'.w₂, t'.w₃] =
      transition[f', s', L', e'; t'.p, t'.p₁, t'.p₃; t'.w₁, t'.w₃]) :
    overlap[a ≫ f, a, a; rfl, rfl] = 𝟙 _ ∧
      restricted[r, t.p₁, t.p₂; t.w₁, t.w₂] ≫ restricted[r, t.p₂, t.p₃; t.w₂, t.w₃] =
        restricted[r, t.p₁, t.p₃; t.w₁, t.w₃] := by
  constructor
  · have h₀ := pullHom'_eq_relativeOverlapTransition F f f' a b square s s' L e
      e' he f' (𝟙 X') (𝟙 X') (Category.id_comp f') (Category.id_comp f')
    have h := relativeOverlapTransition_eq F f f' a b square s L e
      f' (𝟙 X') (𝟙 X') (Category.id_comp f') (Category.id_comp f')
      (a ≫ f) a a square.symm (Category.id_comp a) (Category.id_comp a)
    let c := (Cat.Hom.toNatIso (F.mapComp' a.op.toLoc (𝟙 X').op.toLoc a.op.toLoc
      (congrArg (fun v : X' ⟶ X => v.op.toLoc) (Category.id_comp a)))).app L
    exact conjugated_id c _ (h.symm.trans (h₀.symm.trans identity))
  · have h₁₂ := pullHom'_eq_relativeOverlapTransition F f f' a b square s s' L e
      e' he t'.p t'.p₁ t'.p₂ t'.w₁ t'.w₂
    have h₂₃ := pullHom'_eq_relativeOverlapTransition F f f' a b square s s' L e
      e' he t'.p t'.p₂ t'.p₃ t'.w₂ t'.w₃
    have h₁₃ := pullHom'_eq_relativeOverlapTransition F f f' a b square s s' L e
      e' he t'.p t'.p₁ t'.p₃ t'.w₁ t'.w₃
    have h₁₂' := relativeOverlapTransition_eq F f f' a b square s L e
      t'.p t'.p₁ t'.p₂ t'.w₁ t'.w₂ (r ≫ t.p) (r ≫ t.p₁) (r ≫ t.p₂) r₀ r₁ r₂
    have h₂₃' := relativeOverlapTransition_eq F f f' a b square s L e
      t'.p t'.p₂ t'.p₃ t'.w₂ t'.w₃ (r ≫ t.p) (r ≫ t.p₂) (r ≫ t.p₃) r₀ r₂ r₃
    have h₁₃' := relativeOverlapTransition_eq F f f' a b square s L e
      t'.p t'.p₁ t'.p₃ t'.w₁ t'.w₃ (r ≫ t.p) (r ≫ t.p₁) (r ≫ t.p₃) r₀ r₁ r₃
    let c₁ := (Cat.Hom.toNatIso (F.mapComp' a.op.toLoc t'.p₁.op.toLoc
      (r ≫ t.p₁).op.toLoc (by rw [← r₁]; rfl))).app L
    let c₂ := (Cat.Hom.toNatIso (F.mapComp' a.op.toLoc t'.p₂.op.toLoc
      (r ≫ t.p₂).op.toLoc (by rw [← r₂]; rfl))).app L
    let c₃ := (Cat.Hom.toNatIso (F.mapComp' a.op.toLoc t'.p₃.op.toLoc
      (r ≫ t.p₃).op.toLoc (by rw [← r₃]; rfl))).app L
    refine conjugated_comp c₁ c₂ c₃ _ _ _ ?_
    exact (congrArg₂ (· ≫ ·) (h₁₂'.symm.trans h₁₂.symm) (h₂₃'.symm.trans h₂₃.symm)).trans
      (compose.trans (h₁₃.trans h₁₃'))

end
end Fpt.MilneConstant
