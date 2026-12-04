import Fpt.References.BrauerReciprocity.CyclicNormRestriction

/-! Interpret restriction of a cyclic class in a copy of the splitting field
over the completion. The embeddings of the global field can be chosen independently. -/
namespace Fpt.BrauerReciprocity
open Fpt.PoonenStoll Fpt.MilneTate.BrauerStage TauCeti
noncomputable section
set_option maxHeartbeats 1500000
variable {K L D : Type} [Field K] [Field L] [Field D] [Algebra K L] [Algebra L D]
  [Algebra K D] [IsScalarTower K L D] [FiniteDimensional L D] [IsGalois L D]

private def embeddedCopy (v : D →ₐ[L] SeparableClosure L) : Stage L where
  toIntermediateField := v.fieldRange
  finiteDimensional := FiniteDimensional.of_injective v.equivFieldRange.symm.toLinearMap
    v.equivFieldRange.symm.injective
  isGalois := IsGalois.of_algEquiv v.equivFieldRange

theorem cyclic_norm_on_base_change
    (j : SeparableClosure K →ₐ[K] SeparableClosure L)
    (E : Stage K) [IsCyclic Gal(E/K)] (g : Gal(E/K)) (hg : ∀ s, s ∈ Subgroup.zpowers g)
    (i : E →ₐ[K] D) (β : E) (gen : Algebra.adjoin L {i β} = ⊤) (a : Kˣ) :
    Brauer.restrictionWith j (inflation E (cyclicClassAdd E g hg (.ofMul a))) = 0 ↔
      ∃ x : D, Algebra.norm L x = algebraMap K L (a : K) := by
  let v : D →ₐ[L] SeparableClosure L := IsSepClosed.lift
  let U := embeddedCopy v
  let e : D ≃ₐ[L] U := v.equivFieldRange
  let p := j.comp E.val
  let q := (v.restrictScalars K).comp i
  obtain ⟨τ, hτ⟩ := p.exists_comp_eq_of_normal q
  have align (z : E) : j (τ z : E) = v (i z) := DFunLike.congr_fun hτ z
  have inside : E.toIntermediateField.map j ≤ U.toIntermediateField.restrictScalars K := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨z, hz⟩ := τ.surjective (⟨t, ht⟩ : E)
    exact ⟨i z, (align z).symm.trans (congrArg (fun s : E => j s.val) hz)⟩
  have emb (z : E) : embeddedStage j E U inside (τ z) = e (i z) := Subtype.ext (align z)
  have inj : Function.Injective (stageRestriction j E U inside) := by
    intro s t h
    have eq : s.toAlgHom.comp e.toAlgHom = t.toAlgHom.comp e.toAlgHom := by
      apply AlgHom.ext_of_adjoin_eq_top gen
      intro z hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      change s (e (i β)) = t (e (i β))
      rw [← emb, ← stageRestriction_apply, ← stageRestriction_apply, h]
    exact AlgEquiv.ext fun u => by
      obtain ⟨z, rfl⟩ := e.surjective u
      exact DFunLike.congr_fun eq z
  apply (restriction_cyclic_eq_zero_iff_norm j E U inside inj g hg a).trans
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨e.symm x, (Algebra.norm_eq_of_algEquiv e.symm x).trans hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨e x, (Algebra.norm_eq_of_algEquiv e x).trans hx⟩

end
end Fpt.BrauerReciprocity
