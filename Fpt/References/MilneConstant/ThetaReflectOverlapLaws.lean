import Fpt.References.MilneConstant.ThetaNormalizedPullback

/-! Pullback reflects the normalized overlap laws when it is injective on the relevant Hom sets. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.DescentData' CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open Opposite

universe u v u' v'
noncomputable section
set_option quotPrecheck false

variable {C : Type u} [Category.{v} C]
  (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'})
  {X Y : C} (f : X ⟶ Y) (s : ChosenPullback f f) (t : ChosenPullback₃ s s s)
  (L : F.obj (.mk (op X)))
  (e : (F.map s.p₁.op.toLoc).toFunctor.obj L ⟶ (F.map s.p₂.op.toLoc).toFunctor.obj L)

local notation "transition[" w "," a "," b ";" ha "," hb "]" =>
  pullHom' (F := F) (f := fun _ : Unit => f) (sq := fun _ _ => s)
    (obj := fun _ => L) (obj' := fun _ => L) (fun _ _ => e)
    w (i₁ := ()) (i₂ := ()) a b ha hb

set_option backward.isDefEq.respectTransparency false in
theorem reflect_normalized_overlap_laws {X' W' : C}
    (p : X' ⟶ X) (r : W' ⟶ t.pullback)
    (identity : transition[p ≫ f, p, p; rfl, rfl] = 𝟙 _)
    (compose :
      transition[r ≫ t.p, r ≫ t.p₁, r ≫ t.p₂;
          (Category.assoc _ _ _).trans (congrArg (r ≫ ·) t.w₁),
          (Category.assoc _ _ _).trans (congrArg (r ≫ ·) t.w₂)] ≫
        transition[r ≫ t.p, r ≫ t.p₂, r ≫ t.p₃;
          (Category.assoc _ _ _).trans (congrArg (r ≫ ·) t.w₂),
          (Category.assoc _ _ _).trans (congrArg (r ≫ ·) t.w₃)] =
        transition[r ≫ t.p, r ≫ t.p₁, r ≫ t.p₃;
          (Category.assoc _ _ _).trans (congrArg (r ≫ ·) t.w₁),
          (Category.assoc _ _ _).trans (congrArg (r ≫ ·) t.w₃)]) :
    (F.map p.op.toLoc).toFunctor.map
        (transition[f, 𝟙 X, 𝟙 X; Category.id_comp f, Category.id_comp f]) = 𝟙 _ ∧
      (F.map r.op.toLoc).toFunctor.map
        (transition[t.p, t.p₁, t.p₂; t.w₁, t.w₂] ≫ transition[t.p, t.p₂, t.p₃; t.w₂, t.w₃]) =
      (F.map r.op.toLoc).toFunctor.map (transition[t.p, t.p₁, t.p₃; t.w₁, t.w₃]) := by
  have normalized {Z W : C} (v : Z ⟶ W) (w : W ⟶ Y)
      (a b : W ⟶ X) (ha : a ≫ f = w) (hb : b ≫ f = w) :
      pullHom (F := F) (transition[w, a, b; ha, hb])
        v (v ≫ a) (v ≫ b) rfl rfl =
      transition[v ≫ w, v ≫ a, v ≫ b;
        (Category.assoc _ _ _).trans (congrArg (v ≫ ·) ha),
        (Category.assoc _ _ _).trans (congrArg (v ≫ ·) hb)] :=
    pullHom_pullHom' (F := F) (f := fun _ : Unit => f) (sq := fun _ _ => s)
      (obj := fun _ => L) (obj' := fun _ => L) (fun _ _ => e)
      v w (v ≫ w) (i₁ := ()) (i₂ := ()) a b (v ≫ a) (v ≫ b) rfl ha hb rfl rfl
  constructor
  · have hp : p ≫ 𝟙 X = p := Category.comp_id p
    let c := transition[f, 𝟙 X, 𝟙 X; Category.id_comp f, Category.id_comp f]
    have hn : pullHom c p p p hp hp = transition[p ≫ f, p, p; rfl, rfl] :=
      pullHom_pullHom' (F := F) (f := fun _ : Unit => f) (sq := fun _ _ => s)
        (obj := fun _ => L) (obj' := fun _ => L) (fun _ _ => e)
        p f (p ≫ f) (i₁ := ()) (i₂ := ()) (𝟙 X) (𝟙 X) p p rfl
        (Category.id_comp f) (Category.id_comp f) hp hp
    have he := hn.trans (identity.trans
      (normalizedPullback_id (F := F) (L₁ := L) p p hp).symm)
    exact (pullback_map_eq_of_normalizedPullback_eq p p p hp hp c _ he).trans
      ((F.map p.op.toLoc).toFunctor.map_id _)
  · let a := transition[t.p, t.p₁, t.p₂; t.w₁, t.w₂]
    let b := transition[t.p, t.p₂, t.p₃; t.w₂, t.w₃]
    let c := transition[t.p, t.p₁, t.p₃; t.w₁, t.w₃]
    have h₁ := normalized r t.p t.p₁ t.p₂ t.w₁ t.w₂
    have h₂ := normalized r t.p t.p₂ t.p₃ t.w₂ t.w₃
    have h₃ := normalized r t.p t.p₁ t.p₃ t.w₁ t.w₃
    have h := (normalizedPullback_comp r (r ≫ t.p₁) (r ≫ t.p₂) (r ≫ t.p₃) rfl rfl rfl a b).trans
      ((congrArg₂ (· ≫ ·) h₁ h₂).trans (compose.trans h₃.symm))
    exact pullback_map_eq_of_normalizedPullback_eq r (r ≫ t.p₁) (r ≫ t.p₃) rfl rfl (a ≫ b) c h

end
end Fpt.MilneConstant
