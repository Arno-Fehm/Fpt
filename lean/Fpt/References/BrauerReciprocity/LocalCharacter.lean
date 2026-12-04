import Fpt.References.BrauerReciprocity.EmbeddedStages
import Fpt.References.MilneTate.BrauerLocal.TauCharacterInvariant
import Fpt.References.MilneTate.BrauerLocal.TauNaturality

/-! Compute the restriction of a global cyclic class using any unramified
local stage containing the image of the global splitting field. The local
stage can have any degree, including a degree larger than the local splitting degree. -/
namespace Fpt.BrauerReciprocity
open Fpt.PoonenStoll Fpt.MilneTate.BrauerLocal Fpt.MilneTate.BrauerStage
open TauCeti TauCeti.ClassFieldTheory
noncomputable section
set_option maxHeartbeats 1500000

theorem invariant_restriction_cyclic {K L : Type} [Field K] [Field L] [Algebra K L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (j : SeparableClosure K →ₐ[K] SeparableClosure L)
    (E : Stage K) [IsCyclic Gal(E/K)] (g : Gal(E/K)) (hg : ∀ s, s ∈ Subgroup.zpowers g)
    (χ : Additive Gal(E/K) →+ AddCircle (1 : ℚ))
    (hχ : χ (.ofMul g) = ((1 / Module.finrank K E : ℚ) : AddCircle (1 : ℚ)))
    (U : Stage L) [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [ValuativeExtension L U] [IsUnramified L U]
    (inside : E.toIntermediateField.map j ≤ U.toIntermediateField.restrictScalars K) (a : Kˣ) :
    invariant L (Brauer.restrictionWith j (inflation E (cyclicClassAdd E g hg (.ofMul a)))) =
      (normalizedValuation L (Units.map (algebraMap K L) a)).toAdd •
        χ (.ofMul (stageRestriction j E U inside (frobeniusAlgEquiv (K:=L) (L:=U)))) := by
  let χE := χ.comp (AlgEquiv.restrictNormalHom (K₁ := SeparableClosure K) E.toIntermediateField).toAdditive
  let χU := χ.comp (stageRestriction j E U inside).toAdditive
  have eq : χE.comp (absoluteGaloisGroupMap j : AbsoluteGaloisGroup L →* _).toAdditive =
      χU.comp (AlgEquiv.restrictNormalHom (K₁ := SeparableClosure L) U.toIntermediateField).toAdditive := by
    ext γ
    apply congrArg (fun t : Gal(E/K) => χ (.ofMul t))
    exact (stageRestriction_res j E U inside γ _ (absoluteGaloisGroupMap_commutes j γ)).symm
  rw [inflation_cyclicClassAdd_eq_characterClass E g hg χ hχ,characterClass_restrictionWith]
  have congrClass {α β : Additive (AbsoluteGaloisGroup L) →+ AddCircle (1 : ℚ)}
      (h : α = β) (ha hb) (b : Lˣ) : characterClass L α ha b = characterClass L β hb b := by
    subst β
    rfl
  exact (congrArg (invariant L) (congrClass eq _ _ _)).trans (invariant_characterClass_unramified U χU _)

end
end Fpt.BrauerReciprocity
