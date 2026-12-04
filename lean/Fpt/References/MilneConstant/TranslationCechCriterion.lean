import Fpt.References.MilneConstant.ThetaTranslationGluing
import Fpt.References.MilneConstant.ThetaPullbackComposition

/-! Checking effective descent on the translation charts of the kernel pair. -/
namespace Fpt.MilneConstant
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open CategoryTheory.Pseudofunctor.DescentData' CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open TateGraph
universe u
noncomputable section
set_option quotPrecheck false
variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A H B : Over (Spec (.of k))} [GrpObj A] [GrpObj H]
variable (i : H ⟶ A) [IsMonHom i] [Etale H.hom] {q : A ⟶ B}
variable (ker : IsPullback (snd H A).left (translateBy i).left q.left q.left)
variable (sq : ChosenPullback q.left q.left) (triple : ChosenPullback₃ sq sq sq)
local notation "Point" => (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ H)
local notation "chart[" h "," g "]" => tripleTranslationChart i ker sq triple h g
local notation "tr[" h "]" => (kernelPointTranslation i h).left
local notation "𝓜" => Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁

private theorem tr_one : tr[(1 : Point)] = 𝟙 A.left := by
  have h : kernelPointTranslation i (1 : Point) = 𝟙 A := by
    simp [kernelPointTranslation, MonObj.one_comp, MonObj.comp_one]
  exact congrArg Over.Hom.left h

private theorem tr_mul (h g : Point) : tr[h] ≫ tr[g] = tr[h*g] :=
  congrArg Over.Hom.left (kernelPointTranslation_comp i h g)

local notation "comparison[" L "," e "," w "," j "," l "]" =>
  pullHom' (F := 𝓜) (f := fun _ : Unit => q.left) (sq := fun _ _ => sq)
    (obj := fun _ => L) (obj' := fun _ => L) (fun _ _ => e)
    w (i₁ := ()) (i₂ := ()) j l

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The unit and composition equations can be checked on the geometric
translation charts. -/
theorem cechLaws_of_translation_charts (L : A.left.Modules)
    (e : (Scheme.Modules.pullback sq.p₁).obj L ⟶ (Scheme.Modules.pullback sq.p₂).obj L)
    (identity : pullHom (F := 𝓜) e (chosenTranslationGraph i ker sq 1) (𝟙 A.left) (𝟙 A.left)
      (chosenTranslationGraph_p₁ i ker sq 1) ((chosenTranslationGraph_p₂ i ker sq 1).trans (tr_one i)) = 𝟙 _)
    (compose : ∀ h g : Point,
      pullHom (F := 𝓜) e (chart[h,g] ≫ triple.p₁₂) (𝟙 A.left) tr[h] (by simp) (by simp) ≫
      pullHom (F := 𝓜) e (chart[h,g] ≫ triple.p₂₃) tr[h] tr[h*g] (by simp) (by simp [tr_mul]) =
      pullHom (F := 𝓜) e (chart[h,g] ≫ triple.p₁₃) (𝟙 A.left) tr[h*g] (by simp) (by simp)) :
    (comparison[L,e,q.left,𝟙 A.left,𝟙 A.left] = 𝟙 _) ∧
      (comparison[L,e,triple.p,triple.p₁,triple.p₂] ≫ comparison[L,e,triple.p,triple.p₂,triple.p₃] =
        comparison[L,e,triple.p,triple.p₁,triple.p₃]) := by
  constructor
  · rw [pullHom'_eq_pullHom _ _ _ _ (chosenTranslationGraph i ker sq 1)
      (hp₂ := (chosenTranslationGraph_p₂ i ker sq 1).trans (tr_one i))]
    exact identity
  · rw [pullHom'_eq_pullHom _ _ _ _ triple.p₁₂, pullHom'_eq_pullHom _ _ _ _ triple.p₂₃,
      pullHom'_eq_pullHom _ _ _ _ triple.p₁₃]
    apply modules_hom_ext_on_cover (tripleTranslationCover i ker sq triple)
    rintro ⟨h,g⟩
    let c := chart[h,g]
    have h₁ : c ≫ triple.p₁ = 𝟙 A.left := by
      rw [← triple.p₁₂_p₁, ← Category.assoc, tripleTranslationChart_p₁₂, chosenTranslationGraph_p₁]
    have h₂ : c ≫ triple.p₂ = tr[h] := by
      rw [← triple.p₁₂_p₂, ← Category.assoc, tripleTranslationChart_p₁₂, chosenTranslationGraph_p₂]
    have h₃ : c ≫ triple.p₃ = tr[h*g] := by
      rw [← triple.p₁₃_p₃, ← Category.assoc, tripleTranslationChart_p₁₃, chosenTranslationGraph_p₂]
    apply map_comp_eq_of_pullHom_comp c h₁ h₂ h₃ L
    simp only [pullHom_pullHom]
    exact compose h g

variable [IsAffineHom q.left] [Flat q.left] [Surjective q.left]

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- It suffices to check the diagonal on the unit graph and the cocycle on
the charts indexed by two successive geometric kernel elements. -/
theorem exists_lineBundle_of_translation_charts (L : A.left.Modules) [L.IsInvertible]
    (e : (Scheme.Modules.pullback sq.p₁).obj L ⟶ (Scheme.Modules.pullback sq.p₂).obj L)
    (identity : pullHom (F := 𝓜) e (chosenTranslationGraph i ker sq 1) (𝟙 A.left) (𝟙 A.left)
      (chosenTranslationGraph_p₁ i ker sq 1) ((chosenTranslationGraph_p₂ i ker sq 1).trans (tr_one i)) = 𝟙 _)
    (compose : ∀ h g : Point,
      pullHom (F := 𝓜) e (chart[h,g] ≫ triple.p₁₂) (𝟙 A.left) tr[h] (by simp) (by simp) ≫
      pullHom (F := 𝓜) e (chart[h,g] ≫ triple.p₂₃) tr[h] tr[h*g] (by simp) (by simp [tr_mul]) =
      pullHom (F := 𝓜) e (chart[h,g] ≫ triple.p₁₃) (𝟙 A.left) tr[h*g] (by simp) (by simp)) :
    ∃ M : B.left.Modules, M.IsInvertible ∧ Nonempty ((Scheme.Modules.pullback q.left).obj M ≅ L) := by
  obtain ⟨unit, comp⟩ := cechLaws_of_translation_charts i ker sq triple L e identity compose
  exact exists_lineBundle_of_cech q.left sq triple L e unit comp

end
end Fpt.MilneConstant
