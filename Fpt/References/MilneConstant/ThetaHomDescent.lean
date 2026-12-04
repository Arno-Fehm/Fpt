import Nyll.AlgebraicCurves.Geometry.Sheaves.Descent.InvertibleToDescentDataMapBijective
import WeilConjectures.AlgebraicGeometry.Modules.Invertible
import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime

/-! Descent of morphisms between line bundles from the double overlap. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.Pseudofunctor

universe u
noncomputable section
set_option quotPrecheck false

variable {X Y : Scheme.{u}} (q : X ⟶ Y)
local notation "𝓜" => Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁
local notation "D[" L "]" => ((𝓜).toDescentData (fun _ : Unit => q)).obj L

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A morphism between the pulled-back line bundles descends uniquely
if it intertwines the canonical transitions on the chosen double overlap. -/
theorem existsUnique_lineBundle_hom_of_cech [IsAffineHom q] [Flat q] [Surjective q]
    (sq : ChosenPullback q q) (triple : ChosenPullback₃ sq sq sq)
    (M N : Y.Modules) [M.IsInvertible] [N.IsInvertible]
    (a : (Scheme.Modules.pullback q).obj M ⟶ (Scheme.Modules.pullback q).obj N)
    (compatibility : (Scheme.Modules.pullback sq.p₁).map a ≫
        (D[N]).hom sq.p (i₁ := ()) (i₂ := ()) sq.p₁ sq.p₂ sq.hp₁ sq.hp₂ =
      (D[M]).hom sq.p (i₁ := ()) (i₂ := ()) sq.p₁ sq.p₂ sq.hp₁ sq.hp₂ ≫
        (Scheme.Modules.pullback sq.p₂).map a) :
    ∃! b : M ⟶ N, (Scheme.Modules.pullback q).map b = a := by
  let familySq := fun _ _ : Unit => sq
  let familyTriple := fun _ _ _ : Unit => triple
  let a' : DescentData'.ofDescentData familySq familyTriple (D[M]) ⟶
      DescentData'.ofDescentData familySq familyTriple (D[N]) :=
    { hom _ := a
      comm i j := by
        cases i
        cases j
        exact compatibility }
  let descentMap : (D[M]) ⟶ (D[N]) :=
    { hom _ := a
      comm _ Z _ _ f₁ f₂ h₁ h₂ := by
        simpa only [DescentData'.pullHom'_ofDescentData_hom] using
          (DescentData'.comm a' Z f₁ f₂ h₁ h₂) }
  have m : M.NyllIsInvertible := ⟨Scheme.Modules.IsInvertible.exists_isoUnit (M := M)⟩
  have n : N.NyllIsInvertible := ⟨Scheme.Modules.IsInvertible.exists_isoUnit (M := N)⟩
  have bij := Scheme.Modules.NyllIsInvertible.toDescentData_map_bijective_of_isAffineHom_of_flat_of_surjective
    q M N m n
  obtain ⟨b, hb⟩ := bij.surjective descentMap
  have downstairs : (Scheme.Modules.pullback q).map b = a :=
    congrArg (fun c : (D[M]) ⟶ (D[N]) => c.hom ()) hb
  refine ⟨b, downstairs, fun c hc => bij.injective ?_⟩
  apply DescentData.hom_ext
  intro i
  cases i
  exact hc.trans downstairs.symm

/-- Faithfully flat affine pullback detects equality of morphisms of line bundles. -/
theorem lineBundle_pullback_map_injective [IsAffineHom q] [Flat q] [Surjective q]
    (M N : Y.Modules) [M.IsInvertible] [N.IsInvertible] :
    Function.Injective ((Scheme.Modules.pullback q).map : (M ⟶ N) → _) := by
  intro a b hab
  have m : M.NyllIsInvertible := ⟨Scheme.Modules.IsInvertible.exists_isoUnit (M := M)⟩
  have n : N.NyllIsInvertible := ⟨Scheme.Modules.IsInvertible.exists_isoUnit (M := N)⟩
  apply (Scheme.Modules.NyllIsInvertible.toDescentData_map_bijective_of_isAffineHom_of_flat_of_surjective
    q M N m n).injective
  apply DescentData.hom_ext
  intro i
  cases i
  exact hab

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A compatible isomorphism descends together with its inverse. -/
theorem existsUnique_lineBundle_iso_of_cech [IsAffineHom q] [Flat q] [Surjective q]
    (sq : ChosenPullback q q) (triple : ChosenPullback₃ sq sq sq)
    (M N : Y.Modules) [M.IsInvertible] [N.IsInvertible]
    (e : (Scheme.Modules.pullback q).obj M ≅ (Scheme.Modules.pullback q).obj N)
    (compatibility : (Scheme.Modules.pullback sq.p₁).map e.hom ≫
        (D[N]).hom sq.p (i₁ := ()) (i₂ := ()) sq.p₁ sq.p₂ sq.hp₁ sq.hp₂ =
      (D[M]).hom sq.p (i₁ := ()) (i₂ := ()) sq.p₁ sq.p₂ sq.hp₁ sq.hp₂ ≫
        (Scheme.Modules.pullback sq.p₂).map e.hom) :
    ∃! d : M ≅ N, (Scheme.Modules.pullback q).mapIso d = e := by
  let tM : (Scheme.Modules.pullback sq.p₁).obj ((Scheme.Modules.pullback q).obj M) ⟶
      (Scheme.Modules.pullback sq.p₂).obj ((Scheme.Modules.pullback q).obj M) :=
    (D[M]).hom sq.p (i₁ := ()) (i₂ := ()) sq.p₁ sq.p₂ sq.hp₁ sq.hp₂
  let tN : (Scheme.Modules.pullback sq.p₁).obj ((Scheme.Modules.pullback q).obj N) ⟶
      (Scheme.Modules.pullback sq.p₂).obj ((Scheme.Modules.pullback q).obj N) :=
    (D[N]).hom sq.p (i₁ := ()) (i₂ := ()) sq.p₁ sq.p₂ sq.hp₁ sq.hp₂
  have inverseCompatibility :
      (Scheme.Modules.pullback sq.p₁).map e.inv ≫ tM =
        tN ≫ (Scheme.Modules.pullback sq.p₂).map e.inv := by
    apply (cancel_mono ((Scheme.Modules.pullback sq.p₂).map e.hom)).mp
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_map, Category.comp_id]
    change (Scheme.Modules.pullback sq.p₁).map e.inv ≫
      (tM ≫ (Scheme.Modules.pullback sq.p₂).map e.hom) = tN
    rw [← show (Scheme.Modules.pullback sq.p₁).map e.hom ≫ tN =
        tM ≫ (Scheme.Modules.pullback sq.p₂).map e.hom from compatibility,
      Iso.inv_hom_id_map_assoc]
  obtain ⟨b, hb, _⟩ := existsUnique_lineBundle_hom_of_cech q sq triple M N e.hom compatibility
  obtain ⟨c, hc, _⟩ := existsUnique_lineBundle_hom_of_cech q sq triple N M e.inv inverseCompatibility
  let d : M ≅ N :=
    { hom := b
      inv := c
      hom_inv_id := by
        apply lineBundle_pullback_map_injective q M M
        simp only [Functor.map_comp, hb, hc, Iso.hom_inv_id]
        exact ((Scheme.Modules.pullback q).map_id M).symm
      inv_hom_id := by
        apply lineBundle_pullback_map_injective q N N
        simp only [Functor.map_comp, hb, hc, Iso.inv_hom_id]
        exact ((Scheme.Modules.pullback q).map_id N).symm }
  refine ⟨d, Iso.ext hb, fun d' hd' => Iso.ext (lineBundle_pullback_map_injective q M N ?_)⟩
  exact (congrArg Iso.hom hd').trans hb.symm

end
end Fpt.MilneConstant
