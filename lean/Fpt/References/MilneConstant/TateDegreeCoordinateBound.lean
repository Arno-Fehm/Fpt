import Fpt.References.MilneConstant.TateFiniteProjectiveTwistProjection
import Fpt.References.MilneConstant.TatePolynomialProjectiveTarget
import Fpt.References.MilneConstant.TateProjectiveTwistTarget
import Fpt.References.MilneConstant.TateFiniteMorphismGenericRank
import Fpt.References.MilneConstant.TateProjectiveNormSections
import Fpt.References.MilneConstant.TateRationalSectionCoefficients
import Fpt.References.MilneConstant.TateProjectiveTwistCoordinateCount
import WeilConjectures.AlgebraicGeometry.Cohomology.Projective.Finiteness

/-! Degree-only bounds for complete projective linear systems. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory TopologicalSpace ProjectiveSpace Scheme.Modules

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem finrankH_le_of_finite_projectiveNorm {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k)) [IsProper f]
    (d : ℕ) (q : X ⟶ ℙ(ULift.{u} (Fin (d + 1)); Spec (.of k)))
    [IsIntegral (ℙ(ULift.{u} (Fin (d + 1)); Spec (.of k)))] [IsFinite q] [Surjective q]
    (hq : q ≫ ℙ(ULift.{u} (Fin (d + 1)); Spec (.of k)) ↘ Spec (.of k) = f)
    (hL : IsVeryAmple f (twistRestrict q 1)) :
    letI : X.Over (Spec (.of k)) := ⟨f⟩
    (twistRestrict q 1).finrankH k 0 ≤ (q.finrank
      (genericPoint ℙ(ULift.{u} (Fin (d + 1)); Spec (.of k))) + 1) ^ (d + 1) := by
  classical
  let S := Spec (.of k)
  let n : Type u := ULift.{u} (Fin (d + 1))
  let Y := ℙ(n; S)
  let π := Y ↘ S
  let : X.Over S := ⟨f⟩
  let : Algebra Y.functionField X.functionField :=
    (Scheme.Hom.functionFieldMap q q.denseRange).toAlgebra
  let : Algebra k Y.functionField := (functionFieldConstants (k := k) (X := Y)).toAlgebra
  let : Algebra k X.functionField := (functionFieldConstants (k := k) (X := X)).toAlgebra
  have : FiniteDimensional Y.functionField X.functionField :=
    finite_functionFieldMap_of_locallyQuasiFinite q q.denseRange
  have : IsScalarTower k Y.functionField X.functionField := by
    apply IsScalarTower.of_algebraMap_eq'
    have h := Scheme.Hom.functionFieldMap_comp_germToFunctionField_top q q.denseRange
    have hBase : (q.appTop).hom.comp (Scheme.globalSectionsRingHom k (X := Y)) =
        Scheme.globalSectionsRingHom k (X := X) := by
      change (q.appTop).hom.comp ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop).hom =
        ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom
      rw [← CommRingCat.hom_comp, Category.assoc, ← Scheme.Hom.comp_appTop, hq]
    letI : Nonempty (⊤ : Y.Opens) := nonempty_top_open
    change (functionFieldConstants (k := k) (X := X)) = _
    change _ = (Scheme.Hom.functionFieldMap q q.denseRange).comp
      ((Y.germToFunctionField ⊤).hom.comp (Scheme.globalSectionsRingHom k (X := Y)))
    rw [← RingHom.comp_assoc, h, RingHom.comp_assoc, hBase]
    rfl
  let b := Module.finrank Y.functionField X.functionField
  let L := twistRestrict q 1
  let M := twist n S b
  let V := standardOpen n S
  let W := fun i => q ⁻¹ᵁ V i
  have hcov : ⨆ i, W i = ⊤ := by
    change (⨆ i, q ⁻¹ᵁ standardOpen n S i) = ⊤
    rw [← q.preimage_iSup, iSup_standardOpen]
    rfl
  let z : n := ⟨0⟩
  obtain ⟨y, hy⟩ := exists_mem_all_projectiveStandardOpens (k := k) (n := n)
  obtain ⟨x, hx⟩ := q.surjective y
  have hx' (i : n) : x ∈ W i := by
    change q x ∈ V i
    rw [hx]
    exact hy i
  letI : Nonempty (V z : Y.Opens) := ⟨⟨y, hy z⟩⟩
  letI : Nonempty (W z : X.Opens) := ⟨⟨x, hx' z⟩⟩
  let t (i : n) := twistGenerator n S b i
  let s (i : n) := pullbackSection q (twistGenerator n S 1 i)
  have ht (i : n) : IsFreeGenerator (t i) := isFreeGenerator_twistGenerator n S b i
  have hs (i : n) : IsFreeGenerator (s i) :=
    (isFreeGenerator_twistGenerator n S 1 i).pullback_unit_app q
  let a := rationalSectionCoefficient (k := k) (hs z)
  let c := rationalSectionCoefficient (k := k) (ht z)
  have ha : Function.Injective a :=
    rationalSectionCoefficient_injective W hcov s hs z (fun j => ⟨⟨x, hx' z, hx' j⟩⟩)
  have hX : FiniteDimensionalH k X := hL.finiteDimensionalH
  have hY : FiniteDimensionalH k Y := (isAmple_twist_one_projectiveTwistTarget k d).finiteDimensionalH
  have : L.IsInvertible := hL.isInvertible
  have := IsInvertible.sheafOfModules_isInvertible L
  have : FiniteDimensional k (L.H 0) := hX.finiteDimensional_H L 0
  have : FiniteDimensional k (M.H 0) := hY.finiteDimensional_H M 0
  have hNorm : ∀ v : a.range, Algebra.norm Y.functionField (v : X.functionField) ∈ c.range := by
    rintro ⟨_, x, rfl⟩
    obtain ⟨w, hw⟩ := exists_projective_norm_section q (H.zeroLinearEquiv L x)
    exact ⟨(H.zeroLinearEquiv M).symm w, by
      change Y.germToFunctionField (V z) ((ht z).coeff
        (M.presheaf.map (homOfLE le_top).op
          (H.zeroLinearEquiv M ((H.zeroLinearEquiv M).symm w)))) = _
      rw [LinearEquiv.apply_symm_apply]
      exact hw z⟩
  have h := finrank_le_of_norm_mem_submodule a.range c.range hNorm
  rw [LinearMap.finrank_range_of_inj ha] at h
  have hB := finrank_genericPoint_eq_functionField_of_finite q q.denseRange
  have hc := (c.finrank_range_le).trans (finrankH_twist_le_power k d b)
  rw [hB]
  exact h.trans hc

set_option backward.isDefEq.respectTransparency false in
/-- The dimension of a complete very ample linear series is bounded uniformly
by the dimension of the variety and the top degree of the line bundle. -/
theorem finrankH_le_degree_pow_of_isVeryAmple {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k)) [IsProper f]
    (M : X.Modules) (hM : IsVeryAmple f M) (d : ℕ) (hd : topologicalKrullDim X = d) :
    letI : X.Over (Spec (.of k)) := ⟨f⟩
    M.finrankH k 0 ≤ ((f.degree M).toNat + 1) ^ (d + 1) := by
  let : X.Over (Spec (.of k)) := ⟨f⟩
  have : M.IsInvertible := hM.isInvertible
  have hA : IsAmple f M := ⟨inferInstance, 1, by decide, hM.of_iso (ρ_ M).symm⟩
  have hgen : ∀ x : X, ∃ s : Γ(M, ⊤), GeneratesAt s x := by
    intro x
    obtain ⟨n, χ, _, _, _, ⟨e⟩⟩ := hM
    have hle : (⊤ : X.Opens) ≤ χ ⁻¹ᵁ ⊤ := le_top
    let t (j : n) : Γ(M, ⊤) := M.presheaf.map (homOfLE hle).op
      (e.hom.app _ (pullbackSection χ (twistOneSection n _ j)))
    have ht (j : n) : e.hom.app _ (pullbackSection χ (twistOneSection n _ j)) =
        M.presheaf.map (homOfLE (le_top : χ ⁻¹ᵁ ⊤ ≤ ⊤)).op (t j) := by
      dsimp only [t]
      rw [presheaf_map_homOfLE_map_homOfLE, presheaf_map_id_apply]
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp
      ((iSup_standardOpen n _).ge (Set.mem_univ (χ x)))
    refine ⟨t j, ?_⟩
    rw [← mem_generatingLocus, generatingLocus_eq_preimage_standardOpen e.hom ht j]
    exact hj
  obtain ⟨q, hqF, hq, ⟨e⟩⟩ := exists_finite_projectiveTwist_of_dim f M hA hgen d hd.le
  let S := Spec (.of k)
  let n : Type u := ULift.{u} (Fin (d + 1))
  let Y := ℙ(n; S)
  let π := Y ↘ S
  have : IsIntegral Y := isIntegral_projectiveTwistTarget k d
  have hy : topologicalKrullDim Y = d := topologicalKrullDim_projectiveTwistTarget k d
  have : Surjective q := surjective_of_finite_of_topologicalKrullDim_eq q
    (by rw [hy]; exact WithBot.coe_injective.ne (ENat.natCast_ne_top _)) (hd.trans hy.symm)
  have hdeg := f.degree_pullback π q hq (twist n S 1) (isAmple_twist_one_projectiveTwistTarget k d)
  have hpos : 0 < π.degree (twist n S 1) :=
    π.degree_pos_of_isAmple_of_nonempty _ (isAmple_twist_one_projectiveTwistTarget k d)
  rw [f.degree_congr e] at hdeg
  have habZ : (q.finrank (genericPoint Y) : ℤ) ≤ f.degree M := by
    rw [hdeg]
    exact le_mul_of_one_le_right (Int.natCast_nonneg _) (by omega)
  have hab : q.finrank (genericPoint Y) ≤ (f.degree M).toNat := by omega
  have h := finrankH_le_of_finite_projectiveNorm f d q hq (hM.of_iso e.symm)
  rw [finrankH_congr k e 0] at h
  exact h.trans (Nat.pow_le_pow_left (Nat.succ_le_succ hab) _)

/-- The degree-only section bound applies uniformly to each positive tensor power. -/
theorem finrankH_tensorPow_le_degree_pow_of_isVeryAmple {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k)) [IsProper f]
    (M : X.Modules) (hM : IsVeryAmple f M) (d : ℕ) (hd : topologicalKrullDim X = d)
    {j : ℕ} (hj : 0 < j) :
    letI : X.Over (Spec (.of k)) := ⟨f⟩
    (M.tensorPow j).finrankH k 0 ≤ (j ^ d * (f.degree M).toNat + 1) ^ (d + 1) := by
  have : M.IsInvertible := hM.isInvertible
  have hA : IsAmple f M := ⟨inferInstance, 1, by decide, hM.of_iso (ρ_ M).symm⟩
  have h := finrankH_le_degree_pow_of_isVeryAmple f (M.tensorPow j) (hM.tensorPow hj) d hd
  have hdim : ((topologicalKrullDim X).unbotD 0).toNat = d := by rw [hd]; rfl
  rw [f.degree_tensorPow M hA j, hdim, ← Nat.cast_pow] at h
  have hnonneg := (f.degree_pos_of_isAmple_of_nonempty M hA).le
  rw [Int.toNat_mul (Int.natCast_nonneg _) hnonneg, Int.toNat_natCast] at h
  exact h

end

end Fpt.MilneConstant
