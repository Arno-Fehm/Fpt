import Fpt.References.MilneConstant.TranslationTripleCover
import Fpt.References.MilneConstant.ThetaDisjointGluing

/-! Gluing module morphisms on the kernel pair of a finite étale quotient. -/
namespace Fpt.MilneConstant.TateGraph

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj

universe u
noncomputable section

variable {k : Type u} [Field k]
variable {A H B : Over (Spec (.of k))} [GrpObj A] [GrpObj H]
variable (i : H ⟶ A)
local notation "Point" => (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ H)

/-- The homomorphism on rational points induced by a subgroup inclusion. -/
def kernelPointMap [IsMonHom i] : Point →* (𝟙_ (Over (Spec (.of k))) ⟶ A) where
  toFun h := h ≫ i
  map_one' := by simp
  map_mul' h g := by simp [MonObj.mul_comp]

variable {q : A ⟶ B}
variable (ker : IsPullback (snd H A).left (translateBy i).left q.left q.left)
variable (sq : ChosenPullback q.left q.left)
variable [Etale H.hom] [IsAlgClosed k]

/-- The standard scheme-theoretic fibre product as a chosen overlap. -/
def schemeOverlap {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) : ChosenPullback f g where
  pullback := pullback f g
  p₁ := pullback.fst f g
  p₂ := pullback.snd f g
  condition := pullback.condition
  isLimit := (IsPullback.of_hasPullback f g).isLimit

/-- Take the fibre product over the middle vertex for the triple overlap. -/
def schemeTripleOverlap {X S : Scheme.{u}} {f : X ⟶ S} (D : ChosenPullback f f) :
    ChosenPullback₃ D D D := by
  let E := schemeOverlap D.p₂ D.p₁
  refine { chosenPullback := E, l := (ChosenPullback.LiftStruct.nonempty ?_ (by simp)).some }
  calc
    (E.p₁ ≫ D.p₁) ≫ f = (E.p₁ ≫ D.p₂) ≫ f := by simp only [Category.assoc, D.condition]
    _ = (E.p₂ ≫ D.p₁) ≫ f := by rw [E.condition]
    _ = (E.p₂ ≫ D.p₂) ≫ f := by simp only [Category.assoc, D.condition]

/-- The disjoint open cover of the chosen double overlap by translation graphs. -/
def chosenTranslationCover : sq.pullback.OpenCover :=
  Scheme.Cover.mkOfCovers Point (fun _ => A.left) (chosenTranslationGraph i ker sq)
    (chosenTranslationGraph_covers i ker sq)

omit [GrpObj H] in
/-- Module maps on the translation graphs determine a unique map on the kernel pair. -/
theorem existsUnique_hom_on_translation_graphs {L M : sq.pullback.Modules}
    (maps : ∀ h : Point, (Scheme.Modules.pullback (chosenTranslationGraph i ker sq h)).obj L ⟶
      (Scheme.Modules.pullback (chosenTranslationGraph i ker sq h)).obj M) :
    ∃! e : L ⟶ M, ∀ h : Point,
      (Scheme.Modules.pullback (chosenTranslationGraph i ker sq h)).map e = maps h := by
  let U := chosenTranslationCover i ker sq
  obtain ⟨e, he⟩ := exists_module_hom_of_disjoint_cover U
    (chosenTranslationGraph_disjoint i ker sq) maps
  exact ⟨e, he, fun f hf => modules_hom_ext_on_cover U fun h => (hf h).trans (he h).symm⟩

end
end Fpt.MilneConstant.TateGraph
