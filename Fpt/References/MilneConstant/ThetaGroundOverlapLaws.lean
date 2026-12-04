import Fpt.References.MilneConstant.GroundPolarizedQuotient
import Fpt.References.MilneConstant.ThetaHomDescent
import Fpt.References.MilneConstant.ThetaReflectOverlapLaws

/-! Faithfully flat scalar extension detects the two kernel-action laws. -/

namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.Pseudofunctor.DescentData' Scheme.Modules
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

universe u
noncomputable section
set_option quotPrecheck false

local notation "𝒞" => Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable (s : ChosenPullback f f) (t : ChosenPullback₃ s s s)
variable (L : X.Modules) [L.IsInvertible]
variable (e : (Scheme.Modules.pullback s.p₁).obj L ≅ (Scheme.Modules.pullback s.p₂).obj L)

local notation "comparison[" w "," a "," b ";" ha "," hb "]" =>
  pullHom' (F := 𝒞) (f := fun _ : Unit => f) (sq := fun _ _ => s)
    (obj := fun _ => L) (obj' := fun _ => L) (fun _ _ => e.hom)
    w (i₁ := ()) (i₂ := ()) a b ha hb

private theorem reflect_pullback_identity {X X' : Scheme.{u}} (p : X' ⟶ X)
    [IsAffineHom p] [Flat p] [Surjective p] (M : X.Modules) [M.IsInvertible] (a : M ⟶ M)
    (h : (Scheme.Modules.pullback p).map a = 𝟙 _) : a = 𝟙 M :=
  lineBundle_pullback_map_injective p M M (h.trans ((Scheme.Modules.pullback p).map_id M).symm)

set_option maxHeartbeats 400000 in
private theorem reflect_overlap_identity {X' : Scheme.{u}}
    (p : X' ⟶ X) [IsAffineHom p] [Flat p] [Surjective p]
    (identity : (Scheme.Modules.pullback p).map
      (comparison[f, 𝟙 X, 𝟙 X; Category.id_comp f, Category.id_comp f]) = 𝟙 _) :
    comparison[f, 𝟙 X, 𝟙 X; Category.id_comp f, Category.id_comp f] = 𝟙 _ := by
  let M := (Scheme.Modules.pullback (𝟙 X)).obj L
  let : M.IsInvertible := Scheme.Modules.IsInvertible.pullback (𝟙 X) L
  let d : M ⟶ M := comparison[f, 𝟙 X, 𝟙 X; Category.id_comp f, Category.id_comp f]
  exact reflect_pullback_identity p M d identity

set_option maxHeartbeats 400000 in
private theorem reflect_overlap_composition {W' : Scheme.{u}}
    (r : W' ⟶ t.pullback) [IsAffineHom r] [Flat r] [Surjective r]
    (compose : (Scheme.Modules.pullback r).map (comparison[t.p, t.p₁, t.p₂; t.w₁, t.w₂] ≫
        comparison[t.p, t.p₂, t.p₃; t.w₂, t.w₃]) =
      (Scheme.Modules.pullback r).map (comparison[t.p, t.p₁, t.p₃; t.w₁, t.w₃])) :
    comparison[t.p, t.p₁, t.p₂; t.w₁, t.w₂] ≫ comparison[t.p, t.p₂, t.p₃; t.w₂, t.w₃] =
      comparison[t.p, t.p₁, t.p₃; t.w₁, t.w₃] := by
  let S := (Scheme.Modules.pullback t.p₁).obj L
  let T := (Scheme.Modules.pullback t.p₃).obj L
  let : S.IsInvertible := Scheme.Modules.IsInvertible.pullback t.p₁ L
  let : T.IsInvertible := Scheme.Modules.IsInvertible.pullback t.p₃ L
  let l : S ⟶ T := comparison[t.p, t.p₁, t.p₂; t.w₁, t.w₂] ≫
    comparison[t.p, t.p₂, t.p₃; t.w₂, t.w₃]
  let c : S ⟶ T := comparison[t.p, t.p₁, t.p₃; t.w₁, t.w₃]
  have ir := lineBundle_pullback_map_injective r S T
  exact @ir l c compose

set_option maxHeartbeats 400000 in
/-- The unit and composition equations of a candidate kernel linearization
can be checked after faithful flat affine pullback on their respective schemes. -/
theorem nonempty_overlapLinearization_of_faithfullyFlat_laws {X' W' : Scheme.{u}}
    (p : X' ⟶ X) [IsAffineHom p] [Flat p] [Surjective p]
    (r : W' ⟶ t.pullback) [IsAffineHom r] [Flat r] [Surjective r]
    (identity : (Scheme.Modules.pullback p).map
      (comparison[f, 𝟙 X, 𝟙 X; Category.id_comp f, Category.id_comp f]) = 𝟙 _)
    (compose : (Scheme.Modules.pullback r).map (comparison[t.p, t.p₁, t.p₂; t.w₁, t.w₂] ≫
        comparison[t.p, t.p₂, t.p₃; t.w₂, t.w₃]) =
      (Scheme.Modules.pullback r).map (comparison[t.p, t.p₁, t.p₃; t.w₁, t.w₃])) :
    Nonempty (OverlapLinearization f s t L) :=
  ⟨⟨e, reflect_overlap_identity f s L e p identity,
    reflect_overlap_composition f s t L e r compose⟩⟩

local notation "tripleComparison[" r "," a "," b ";" ha "," hb "]" =>
  comparison[r ≫ t.p, r ≫ a, r ≫ b;
    (Category.assoc _ _ _).trans (congrArg (r ≫ ·) ha),
    (Category.assoc _ _ _).trans (congrArg (r ≫ ·) hb)]

set_option maxHeartbeats 250000 in
/-- The kernel-action equations can be checked in normalized coordinates
on faithful flat affine scalar extensions of the diagonal and triple overlap. -/
theorem nonempty_overlapLinearization_of_normalized_laws {X' W' : Scheme.{u}}
    (p : X' ⟶ X) [IsAffineHom p] [Flat p] [Surjective p]
    (r : W' ⟶ t.pullback) [IsAffineHom r] [Flat r] [Surjective r]
    (identity : comparison[p ≫ f, p, p; rfl, rfl] = 𝟙 _)
    (compose : tripleComparison[r, t.p₁, t.p₂; t.w₁, t.w₂] ≫
        tripleComparison[r, t.p₂, t.p₃; t.w₂, t.w₃] =
      tripleComparison[r, t.p₁, t.p₃; t.w₁, t.w₃]) :
    Nonempty (OverlapLinearization f s t L) := by
  obtain ⟨hid, hcomp⟩ :=
    reflect_normalized_overlap_laws 𝒞 f s t L e.hom p r identity compose
  exact nonempty_overlapLinearization_of_faithfullyFlat_laws f s t L e p r hid hcomp

end
end Fpt.MilneConstant.TateGraph
