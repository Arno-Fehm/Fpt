import Fpt.References.MilneConstant.TateBoundedChartImmersion
import WeilConjectures.AlgebraicGeometry.Cohomology.Projective.Finiteness

/-! A very ample module embeds by a basis of its full space of sections. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory MonObj Scheme.Modules TopologicalSpace ProjectiveSpace

universe u

noncomputable section

private theorem exists_generatesAt_of_sum {X : Scheme.{u}} {M : X.Modules}
    [SheafOfModules.IsInvertible.{u, u, u} M] {I : Type*}
    (I₀ : Finset I) (a : I → Γ(X, ⊤)) (s : I → Γ(M, ⊤)) (x : X)
    (hx : GeneratesAt (∑ i ∈ I₀, a i • s i) x) :
    ∃ i ∈ I₀, GeneratesAt (s i) x := by
  classical
  obtain ⟨W, hxW, -, e, he⟩ := exists_isFreeGenerator M (x := x) (W := ⊤) trivial
  let c (i : I) := he.coeff (M.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op (s i))
  have hs (i : I) :
      M.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op (s i) = c i • e :=
    (he.coeff_smul _).symm
  let d (i : I) := X.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op (a i) * c i
  have hr : M.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op (∑ i ∈ I₀, a i • s i) =
      (∑ i ∈ I₀, d i) • e := by
    rw [map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Scheme.Modules.map_smul, hs, smul_smul]
  have hle (t : Finset I) : X.basicOpen (∑ i ∈ t, d i) ≤ ⨆ i ∈ t, X.basicOpen (c i) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      rw [Finset.sum_insert hi]
      refine (X.basicOpen_add_le _ _).trans (sup_le ?_ (ih.trans ?_))
      · change X.basicOpen (X.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op (a i) * c i) ≤ _
        rw [X.basicOpen_mul]
        exact inf_le_right.trans (le_iSup₂_of_le i (Finset.mem_insert_self i t) le_rfl)
      · exact iSup₂_le fun j hj => le_iSup₂_of_le j (Finset.mem_insert_of_mem hj) le_rfl
  have hxD := hle I₀ (mem_basicOpen_of_generatesAt he hr hxW hx)
  obtain ⟨i, hi, hxi⟩ : ∃ i ∈ I₀, x ∈ X.basicOpen (c i) := by
    simpa only [Opens.mem_iSup, exists_prop] using hxD
  exact ⟨i, hi, generatesAt_of_mem_basicOpen he (hs i) hxi⟩

/-- The projective embedding associated with a basis of all global sections of a
very ample module has exactly `h⁰(M)` homogeneous coordinates. -/
theorem exists_completeLinearSeries_isClosedImmersion {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (M : X.Modules) (hM : IsVeryAmple (X ↘ Spec (.of k)) M) :
    let n : Type u := ULift.{u} (Fin (M.finrankH k 0))
    ∃ i : X ⟶ ℙ(n; Spec (.of k)), IsClosedImmersion i ∧
      i ≫ ℙ(n; Spec (.of k)) ↘ Spec (.of k) = X ↘ Spec (.of k) ∧
      Nonempty (twistRestrict i 1 ≅ M) := by
  classical
  let f := X ↘ Spec (.of k)
  have := hM.isInvertible
  have := IsInvertible.sheafOfModules_isInvertible M
  have := hM.finiteDimensionalH
  let b := (Module.finBasis k (M.H 0)).reindex Equiv.ulift.symm
  let n : Type u := ULift.{u} (Fin (M.finrankH k 0))
  let s (q : n) := H.zeroLinearEquiv M (b q)
  obtain ⟨l, χ, _, hχ, hχf, ⟨e⟩⟩ := hM
  have hle : (⊤ : X.Opens) ≤ χ ⁻¹ᵁ ⊤ := le_top
  let t (j : l) : Γ(M, ⊤) := M.presheaf.map (homOfLE hle).op
    (e.hom.app _ (pullbackSection χ (twistOneSection l _ j)))
  have ht (j : l) : e.hom.app _ (pullbackSection χ (twistOneSection l _ j)) =
      M.presheaf.map (homOfLE (le_top : χ ⁻¹ᵁ ⊤ ≤ ⊤)).op (t j) := by
    dsimp only [t]
    rw [presheaf_map_homOfLE_map_homOfLE, presheaf_map_id_apply]
  let a (j : l) (q : n) : Γ(Spec (.of k), ⊤) :=
    (Scheme.ΓSpecIso (.of k)).inv (b.repr ((H.zeroLinearEquiv M).symm (t j)) q)
  have ha (j : l) : t j = ∑ q, f.appTop (a j q) • s q := by
    have h := congrArg (H.zeroLinearEquiv M)
      (b.sum_repr ((H.zeroLinearEquiv M).symm (t j)))
    rw [LinearEquiv.apply_symm_apply, map_sum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [smul_H_eq_globalSectionsRingHom_smul, LinearEquiv.map_smul]
    rfl
  have hs : ⨆ q, generatingLocus (s q) = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp
      ((iSup_standardOpen l _).ge (Set.mem_univ (χ x)))
    have hgen : GeneratesAt (t j) x := by
      rw [← mem_generatingLocus, generatingLocus_eq_preimage_standardOpen e.hom ht j]
      exact hj
    rw [ha j] at hgen
    obtain ⟨q, _, hq⟩ := exists_generatesAt_of_sum Finset.univ _ s x hgen
    exact Opens.mem_iSup.mpr ⟨q, hq⟩
  obtain ⟨i, hi, ε, hε, hεs⟩ := exists_hom_twistRestrict s
    (fun q => generatingLocus (s q)) (fun q => isFreeGenerator_generatingLocus (s q)) f hs
  have : Mono χ := ((IsClosedImmersion.iff_isFinite_and_mono χ).mp hχ).2
  have : Mono i := mono_of_eq_sum_smul ε hεs e.hom ht hi ha hχf
  have : IsProper (i ≫ ℙ(n; Spec (.of k)) ↘ Spec (.of k)) := by rw [hi]; infer_instance
  have : IsProper i := IsProper.of_comp i (ℙ(n; Spec (.of k)) ↘ Spec (.of k))
  exact ⟨i, (IsClosedImmersion.iff_isProper_and_mono i).mpr ⟨inferInstance, inferInstance⟩,
    hi, ⟨asIso ε⟩⟩

end

end Fpt.MilneConstant

