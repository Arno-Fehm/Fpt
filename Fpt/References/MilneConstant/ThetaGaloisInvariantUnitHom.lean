import Fpt.References.MilneConstant.ThetaGaloisInvariantSections
import Fpt.References.MilneConstant.ThetaUnitHomPullback

/-! Descent of invariant morphisms out of the unit line bundle. -/

namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory Scheme.Modules
open scoped AlgebraicGeometry.Scheme.Modules

universe u
noncomputable section
set_option quotPrecheck false

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsGalois k K]
  (A : Over (Spec (.of k))) [CompactSpace A.left] [IsSeparated A.hom]

local notation "X" => baseChangedScheme (S := K) A.hom
local notation "p" => baseChangeFst (S := K) A.hom
local notation "Lₖ" L => baseChangedModule (S := K) A.hom L
local notation "pb" => Scheme.Modules.pullback

set_option maxHeartbeats 1000000 in
/-- A Galois-invariant morphism out of the unit on the geometric base
change descends uniquely along the scalar extension. -/
theorem existsUnique_unitHom_of_galoisInvariant
    (L : A.left.Modules) [L.IsQuasicoherent] (a : 𝟙_ (X).Modules ⟶ Lₖ L)
    (compatible : ∀ σ : K ≃ₐ[k] K,
      (pullbackObjUnitIso (geometricGaloisSchemeMap A σ)).inv ≫
        (pb (geometricGaloisSchemeMap A σ)).map a ≫
          (geometricGaloisSchemeMap_lineBundleIso A σ L).hom = a) :
    ∃! b : 𝟙_ A.left.Modules ⟶ L,
      (pullbackObjUnitIso p).inv ≫ (pb p).map b = a := by
  let s := unitHomAddEquiv (Lₖ L) a
  have hs (σ : K ≃ₐ[k] K) : galoisGlobalSectionMap A L σ s = s := by
    let g := geometricGaloisSchemeMap A σ
    let E := geometricGaloisSchemeMap_lineBundleIso A σ L
    let t := (pullbackObjUnitIso g).inv ≫ (pb g).map a
    have h := congrArg (unitHomAddEquiv (Lₖ L)) (compatible σ)
    have h₁ := congrArg (E.hom.app ⊤) (unitHomAddEquiv_pullback g (Lₖ L) a)
    have h₂ := unitHomAddEquiv_comp t E.hom
    have h₃ := congrArg (unitHomAddEquiv (Lₖ L))
      (Category.assoc (pullbackObjUnitIso g).inv ((pb g).map a) E.hom)
    exact h₁.symm.trans (h₂.symm.trans (h₃.trans h))
  obtain ⟨t, ht, unique⟩ := existsUnique_globalSection_of_galoisInvariant A L s hs
  let b := (unitHomAddEquiv L).symm t
  have hb : unitHomAddEquiv L b = t := (unitHomAddEquiv L).apply_symm_apply t
  refine ⟨b, ?_, ?_⟩
  · apply (unitHomAddEquiv (Lₖ L)).injective
    exact (unitHomAddEquiv_pullback p L b).trans
      ((congrArg (pullbackΓ p L) hb).trans ht)
  · intro c hc
    apply (unitHomAddEquiv L).injective
    refine Eq.trans ?_ hb.symm
    apply unique
    exact (unitHomAddEquiv_pullback p L c).symm.trans
      (congrArg (unitHomAddEquiv (Lₖ L)) hc)

end
end Fpt.MilneConstant.TateGraph
