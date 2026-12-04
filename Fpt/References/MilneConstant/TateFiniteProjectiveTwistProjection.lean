import Fpt.References.MilneConstant.TateFiniteLinearProjection
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.OfInvertible

/-! The finite linear projection with its actual pulled-back twisting bundle. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory TopologicalSpace Scheme.Modules
open ProjectiveSpace

universe u

noncomputable section

/-- An ample globally generated line bundle on a proper scheme of dimension at
most `d` over an infinite field is the pullback of `𝒪(1)` by a finite morphism
to projective `d`-space. -/
theorem exists_finite_projectiveTwist_of_dim {k : Type u} [Field k] [Infinite k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (M : X.Modules)
    (hM : IsAmple f M) (hgen : ∀ x : X, ∃ s : Γ(M, ⊤), GeneratesAt s x)
    (d : ℕ) (hd : topologicalKrullDim X ≤ d) :
    ∃ q : X ⟶ ℙ(ULift.{u} (Fin (d + 1)); Spec (.of k)),
      IsFinite q ∧ (q ≫ ℙ(ULift.{u} (Fin (d + 1)); Spec (.of k)) ↘ Spec (.of k)) = f ∧
      Nonempty ((Scheme.Modules.pullback q).obj
        (ProjectiveSpace.twist (ULift.{u} (Fin (d + 1))) (Spec (.of k)) 1) ≅ M) := by
  have : M.IsInvertible := hM.isInvertible
  let : X.Over (Spec (.of k)) := ⟨f⟩
  have : IsProper (X ↘ Spec (.of k)) := inferInstanceAs (IsProper f)
  have : IsNoetherian X := isNoetherian_of_isProper k
  obtain ⟨s, hs⟩ := exists_dim_succ_generatingSections f M hgen d hd
  let n : Type u := ULift.{u} (Fin (d + 1))
  let t (i : n) := s i.down
  have ht : ⨆ i : n, generatingLocus (t i) = ⊤ := by
    rw [← hs]
    exact le_antisymm (iSup_le fun i => le_iSup (fun j => generatingLocus (s j)) i.down)
      (iSup_le fun i => le_iSup (fun j : n => generatingLocus (t j)) ⟨i⟩)
  obtain ⟨q, hq, ε, hε, hsε⟩ := exists_hom_twistRestrict t
    (fun i => generatingLocus (t i)) (fun i => isFreeGenerator_generatingLocus (t i)) f ht
  have : IsProper (q ≫ ℙ(n; Spec (.of k)) ↘ Spec (.of k)) := by rw [hq]; infer_instance
  have : IsProper q := IsProper.of_comp q (ℙ(n; Spec (.of k)) ↘ Spec (.of k))
  refine ⟨q, ?_, hq, ?_⟩
  · refine isFinite_of_isAmple_of_pullback_chart_iso_unit f M hM q
      (standardOpen n (Spec (.of k))) (iSup_standardOpen n _) ?_
    intro i
    let W := q ⁻¹ᵁ standardOpen n (Spec (.of k)) i
    have hFrame : IsFrameOn (t i) W := by
      intro V _ hVW
      have h := ((isFreeGenerator_of_twistRestrict_iso ε hsε i).map hVW).bijective
      rwa [presheaf_map_homOfLE_map_homOfLE] at h
    exact hFrame.nonempty_pullback_iso_unit W le_top le_rfl
  · exact ⟨asIso ε⟩

end

end Fpt.MilneConstant
