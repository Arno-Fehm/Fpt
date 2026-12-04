import Fpt.References.MilneConstant.ProjectiveSectionMultiplication
import Fpt.References.MilneConstant.TateBoundedEmbeddingDescent
import WeilConjectures.AlgebraicGeometry.Cohomology.FlatBaseChangeNaturality
import WeilConjectures.AlgebraicGeometry.Modules.FieldBaseChange

/-! Multiplication by sections of a line bundle after an extension of the ground field. -/

namespace Fpt.MilneConstant

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory TopologicalSpace Scheme
open Scheme.Modules MonObj
open scoped TensorProduct

universe u

noncomputable section

section Pullback

variable {X Y : Scheme.{u}} {L : X.Modules} (p : Y ⟶ X)

/-- The pullback of a section, as a morphism from the unit. -/
def pullbackUnitHom (σ : 𝟙_ X.Modules ⟶ L) : 𝟙_ Y.Modules ⟶ (Scheme.Modules.pullback p).obj L :=
  Functor.LaxMonoidal.ε (Scheme.Modules.pullback p) ≫ (Scheme.Modules.pullback p).map σ

/-- Pullback takes multiplication by a section to multiplication by its pullback. -/
theorem exists_pullback_sectionMulPow (L : X.Modules) (m : ℕ) :
    ∃ (α : (Scheme.Modules.pullback p).obj (L.tensorPow m) ≅
        ((Scheme.Modules.pullback p).obj L).tensorPow m)
      (β : (Scheme.Modules.pullback p).obj (L.tensorPow (m + 1)) ≅
        ((Scheme.Modules.pullback p).obj L).tensorPow (m + 1)),
      ∀ σ : 𝟙_ X.Modules ⟶ L, (Scheme.Modules.pullback p).map (sectionMulPow σ m) ≫ β.hom =
        α.hom ≫ sectionMulPow (pullbackUnitHom p σ) m := by
  let F := Scheme.Modules.pullback p
  obtain ⟨α⟩ := nonempty_pullback_tensorPow_iso p L m
  let β : F.obj (L ⊗ L.tensorPow m) ≅ F.obj L ⊗ (F.obj L).tensorPow m :=
    (Functor.Monoidal.μIso F L (L.tensorPow m)).symm ≪≫ whiskerLeftIso (F.obj L) α
  refine ⟨α, β, fun σ => ?_⟩
  change F.map ((λ_ (L.tensorPow m)).inv ≫ σ ▷ L.tensorPow m) ≫
    Functor.OplaxMonoidal.δ F L (L.tensorPow m) ≫ F.obj L ◁ α.hom =
    α.hom ≫ (λ_ ((F.obj L).tensorPow m)).inv ≫
      (Functor.LaxMonoidal.ε F ≫ F.map σ) ▷ (F.obj L).tensorPow m
  rw [Functor.map_comp, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_leftUnitor_inv]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, comp_whiskerRight]
  rw [← whisker_exchange, ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

/-- The pullback of a global section. -/
def pullbackTop {L : X.Modules} (s : Γ(L, ⊤)) : Γ((Scheme.Modules.pullback p).obj L, ⊤) :=
  pullbackSection p s

/-- The pullback of a section as a morphism and as a section differ by a unit. -/
theorem exists_unit_pullbackUnitHom :
    ∃ g : Γ(Y, ⊤)ˣ, ∀ (L : X.Modules) (s : Γ(L, ⊤)),
      (pullbackUnitHom p (homOfGlobalSection L s)).app ⊤ (unitSectionsEquiv ⊤ 1) =
        (g : Γ(Y, ⊤)) • pullbackTop p s := by
  let F := Scheme.Modules.pullback p
  let ψ : F.obj (𝟙_ X.Modules) ≅ 𝟙_ Y.Modules := pullbackObjUnitIso p
  let a : 𝟙_ Y.Modules ≅ 𝟙_ Y.Modules :=
    Functor.Monoidal.εIso F ≪≫ ψ
  have h1 : IsFreeGenerator (M := 𝟙_ Y.Modules) (U := ⊤) (unitSectionsEquiv ⊤ (1 : Γ(Y, ⊤))) :=
    isFreeGenerator_one ⊤
  obtain ⟨g, hg⟩ := h1.exists_unit_smul_eq (h1.app_hom a)
  refine ⟨g, fun L s => ?_⟩
  let φ : 𝟙_ Y.Modules ⟶ F.obj L := ψ.inv ≫ F.map (homOfGlobalSection L s)
  have hφ : pullbackUnitHom p (homOfGlobalSection L s) = a.hom ≫ φ := by
    change Functor.LaxMonoidal.ε F ≫ F.map _ =
      (Functor.LaxMonoidal.ε F ≫ ψ.hom) ≫ ψ.inv ≫ F.map _
    rw [Category.assoc, Iso.hom_inv_id_assoc]
  have h2 : pullbackSection p ((homOfGlobalSection L s).app ⊤ (1 : Γ(X, ⊤))) =
      φ.app ⊤ (unitSectionsEquiv ⊤ (1 : Γ(Y, ⊤))) :=
    pullbackSection_app_one p (homOfGlobalSection L s)
  rw [homOfGlobalSection_app_one, show (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id] at h2
  rw [hφ, Modules.Hom.comp_app, ConcreteCategory.comp_apply, hg, Modules.Hom.app_smul, ← h2]
  rfl

end Pullback

end

end Fpt.MilneConstant
