import Nyll.AlgebraicCurves.Geometry.Sheaves.Descent.InvertibleIsoToDescentDataIsAffineHom
import WeilConjectures.AlgebraicGeometry.Modules.Invertible
import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime

/-! Effective descent of a line bundle from its comparison on the chosen
double overlap and the cocycle identity on the triple overlap. -/
namespace Fpt.MilneConstant
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.Pseudofunctor.DescentData'
noncomputable section
universe u
variable {X Y : Scheme.{u}} (q : X ⟶ Y)
set_option quotPrecheck false
local notation "𝓜" => Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁

variable (sq : ChosenPullback q q) (triple : ChosenPullback₃ sq sq sq)
    (L : X.Modules)
    (e : (Scheme.Modules.pullback sq.p₁).obj L ⟶ (Scheme.Modules.pullback sq.p₂).obj L)

local notation "transition[" w "," a "," b "]" => pullHom' (F := 𝓜) (f := fun _ : Unit => q)
  (sq := fun _ _ => sq) (obj := fun _ => L) (obj' := fun _ => L)
  (fun _ _ => e) w (i₁ := ()) (i₂ := ()) a b

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private def moduleOverlapData
    (identity : transition[q, 𝟙 X, 𝟙 X] = 𝟙 _)
    (compose : transition[triple.p, triple.p₁, triple.p₂] ≫
      transition[triple.p, triple.p₂, triple.p₃] = transition[triple.p, triple.p₁, triple.p₃]) :
    (𝓜).DescentData' (f := fun _ : Unit => q) (fun _ _ => sq) (fun _ _ _ => triple) :=
    { obj := fun _ => L, hom := fun _ _ => e,
      pullHom'_hom_self := fun _ => identity, pullHom'_hom_comp := fun _ _ _ => compose }

private theorem overlapDataHom_isIso
    (D : (𝓜).DescentData' (f := fun _ : Unit => q) (fun _ _ => sq) (fun _ _ _ => triple)) :
    IsIso (D.hom () ()) := inferInstance

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- A comparison satisfying the unit and composition equations is invertible. -/
theorem isIso_of_cechLaws
    (identity : transition[q, 𝟙 X, 𝟙 X] = 𝟙 _)
    (compose : transition[triple.p, triple.p₁, triple.p₂] ≫
      transition[triple.p, triple.p₂, triple.p₃] = transition[triple.p, triple.p₁, triple.p₃]) :
    IsIso e :=
  overlapDataHom_isIso q sq triple (moduleOverlapData q sq triple L e identity compose)

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- For a finite faithfully flat quotient, the identity and composition
laws on its chosen overlaps suffice to descend the specified line bundle. -/
theorem exists_lineBundle_of_cech [IsAffineHom q] [Flat q] [Surjective q] [L.IsInvertible]
    (identity : transition[q, 𝟙 X, 𝟙 X] = 𝟙 _)
    (compose : transition[triple.p, triple.p₁, triple.p₂] ≫
      transition[triple.p, triple.p₂, triple.p₃] = transition[triple.p, triple.p₁, triple.p₃]) :
    ∃ M : Y.Modules, M.IsInvertible ∧ Nonempty ((Scheme.Modules.pullback q).obj M ≅ L) := by
  let D := moduleOverlapData q sq triple L e identity compose
  have inv (i : Unit) : (D.descentData.obj i).NyllIsInvertible := by
    change L.NyllIsInvertible
    exact ⟨Scheme.Modules.IsInvertible.exists_isoUnit (M := L)⟩
  obtain ⟨M, hM, ⟨w⟩⟩ := Scheme.Modules.NyllIsInvertible.exists_iso_toDescentData_of_isAffineHom_of_flat_of_surjective
    q D.descentData inv
  let component : (𝓜).DescentData (fun _ : Unit => q) ⥤ X.Modules :=
    { obj := fun d => d.obj (), map := fun f => f.hom () }
  exact ⟨M, ⟨hM.exists_trivialization⟩, ⟨component.mapIso w⟩⟩

end
end Fpt.MilneConstant
