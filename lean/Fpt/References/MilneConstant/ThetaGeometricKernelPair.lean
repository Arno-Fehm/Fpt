import Fpt.References.MilneConstant.TranslationRelation
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Connected
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-! Scalar base change of a quotient's kernel pair in translation coordinates. -/
namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj TateGraph

universe u
noncomputable section
set_option quotPrecheck false

variable {S S' : Scheme.{u}} (β : S' ⟶ S)
variable {A H B : Over S} [GrpObj A]
variable (i : H ⟶ A) (q : A ⟶ B)

local notation "F" => Over.pullback β
local notation "A'" => (F).obj A
local notation "H'" => (F).obj H
local notation "i'" => (F).map i
local notation "q'" => (F).map q

local instance pullbackGroup (X : Over S) [GrpObj X] : GrpObj ((F).obj X) := Functor.grpObjObj

/-- In the canonical product coordinates, scalar extension carries a kernel
pair presented by translations to the corresponding geometric kernel pair. -/
theorem isPullback_kernelPair_baseChange
    (ker : IsPullback (snd H A).left (translateBy i).left q.left q.left) :
    IsPullback (snd H' A').left (translateBy i').left (q').left (q').left := by
  have kOver : IsPullback (snd H A) (translateBy i) q q :=
    IsPullback.of_map_of_faithful (Over.forget S) ker
  have kBase := kOver.map (F)
  let e := Functor.Monoidal.μIso (F) H A
  have hfst : e.hom ≫ (F).map (snd H A) = snd H' A' :=
    Functor.Monoidal.μ_snd (F) H A
  have hsnd : e.hom ≫ (F).map (translateBy i) = translateBy i' := by
    change Functor.LaxMonoidal.μ (F) H A ≫ (F).map (translateBy i) = _
    simp only [translateBy, Functor.map_mul, MonObj.comp_mul, Functor.map_comp,
      ← Category.assoc, Functor.Monoidal.μ_snd, Functor.Monoidal.μ_fst]
  have target : IsPullback (snd H' A') (translateBy i') q' q' :=
    kBase.of_iso' e (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simpa using hfst) (by simpa using hsnd) (by simp) (by simp)
  exact target.map (Over.forget S')

end
end Fpt.MilneConstant
