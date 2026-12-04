import Fpt.References.MilneConstant.TateFiniteMorphismNormSections
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.TwistGenerator

/-! Norm sections of the actual twisting sheaves on projective space. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TopologicalSpace ProjectiveSpace Scheme.Modules

universe u

noncomputable section

variable {k : Type u} [Field k] {n : Type u} [Nonempty n]
local notation "S" => Spec (CommRingCat.of k)
local notation "Y" => ℙ(n; S)
local notation "V" => standardOpen n S

/-- The point with all homogeneous coordinates equal to one belongs to every chart. -/
theorem exists_mem_all_projectiveStandardOpens :
    ∃ y : Y, ∀ i, y ∈ V i := by
  let t (_ : n) : Γ(S, ⊤) := 1
  have hs : Ideal.span (Set.range t) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨Classical.arbitrary n, rfl⟩) isUnit_one
  refine ⟨homOfSections (𝟙 S) t hs (IsLocalRing.closedPoint k), fun i => ?_⟩
  change IsLocalRing.closedPoint k ∈ homOfSections (𝟙 S) t hs ⁻¹ᵁ V i
  rw [homOfSections_preimage_standardOpen, Scheme.basicOpen_of_isUnit _ isUnit_one]
  trivial

omit [Nonempty n] in
theorem isIntegrallyClosed_projectiveStandardOpen (i : n) :
    IsIntegrallyClosed Γ(Y, V i) := by
  classical
  let R := CommRingCat.of (MvPolynomial {j : n // j ≠ i} k)
  let e : (V i).toScheme ≅ Spec R := standardOpenIso n S i ≪≫ AffineSpace.SpecIso _ _
  let e' := (Scheme.ΓSpecIso R).symm ≪≫ Scheme.Γ.mapIso e.op ≪≫ (V i).topIso
  exact IsIntegrallyClosed.of_equiv e'.commRingCatIsoToRingEquiv

omit [Nonempty n] in
private theorem twistGenerator_right_eq_smul (b : ℕ) (i j : n) :
    (twist n S b).presheaf.map (homOfLE inf_le_right).op (twistGenerator n S b j) =
      ((ratioUnit n S i j)⁻¹ : Γ(Y, V i ⊓ V j)ˣ).val ^ b •
        (twist n S b).presheaf.map (homOfLE inf_le_left).op (twistGenerator n S b i) := by
  rw [map_twistGenerator_eq_transitionUnit_smul, smul_smul, transitionUnit, zpow_natCast]
  simp only [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, inv_mul_cancel,
    one_pow, Units.val_one, one_smul]

set_option backward.isDefEq.respectTransparency false in
/-- The norms of the local coefficients of a section of pulled-back `𝒪(1)`
are the local coefficients of a section of `𝒪([k(X):k(Y)])`. -/
theorem exists_projective_norm_section {X : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (q : X ⟶ Y) [IsFinite q] [Surjective q]
    (x : Γ(twistRestrict q 1, ⊤)) :
    letI : Algebra (Y).functionField X.functionField :=
      (Scheme.Hom.functionFieldMap q q.denseRange).toAlgebra
    let b := Module.finrank (Y).functionField X.functionField
    let hV : ∀ i, Nonempty (V i : (Y).Opens) := fun i =>
      let h := exists_mem_all_projectiveStandardOpens (k := k) (n := n)
      ⟨⟨h.choose, h.choose_spec i⟩⟩
    let hW : ∀ i, Nonempty (q ⁻¹ᵁ V i : X.Opens) := fun i =>
      let h := exists_mem_all_projectiveStandardOpens (k := k) (n := n)
      let e := q.surjective h.choose
      ⟨⟨e.choose, show q e.choose ∈ V i from e.choose_spec.symm ▸ h.choose_spec i⟩⟩
    ∃ y : Γ(twist n S b, ⊤), ∀ i,
      @Scheme.germToFunctionField Y _ (V i) (hV i) ((isFreeGenerator_twistGenerator n S b i).coeff
        ((twist n S b).presheaf.map (homOfLE le_top).op y)) =
      Algebra.norm (Y).functionField (@Scheme.germToFunctionField X _ (q ⁻¹ᵁ V i) (hW i)
        (((isFreeGenerator_twistGenerator n S 1 i).pullback_unit_app q).coeff
          ((twistRestrict q 1).presheaf.map (homOfLE le_top).op x))) := by
  let : Algebra (Y).functionField X.functionField :=
    (Scheme.Hom.functionFieldMap q q.denseRange).toAlgebra
  let b := Module.finrank (Y).functionField X.functionField
  obtain ⟨y, hy⟩ := exists_mem_all_projectiveStandardOpens (k := k) (n := n)
  obtain ⟨z, hz⟩ := q.surjective y
  have hz' (i : n) : z ∈ q ⁻¹ᵁ V i := by
    change q z ∈ V i
    rw [hz]
    exact hy i
  have hA (i : n) : IsAffineOpen (V i) := by
    exact IsAffine.of_isIso (standardOpenIso n S i ≪≫ AffineSpace.SpecIso _ (.of k)).hom
  exact exists_global_norm_section q q.denseRange V (iSup_standardOpen n S) hA
    isIntegrallyClosed_projectiveStandardOpen (fun i => ⟨⟨y, hy i⟩⟩) (fun i => ⟨⟨z, hz' i⟩⟩)
    (fun i j => ⟨⟨y, hy i, hy j⟩⟩) (fun i j => ⟨⟨z, hz' i, hz' j⟩⟩)
    (twistRestrict q 1) (twist n S b)
    (fun i => pullbackSection q (twistGenerator n S 1 i)) (twistGenerator n S b)
    (fun i => (isFreeGenerator_twistGenerator n S 1 i).pullback_unit_app q)
    (isFreeGenerator_twistGenerator n S b)
    (fun i j => ((ratioUnit n S i j)⁻¹).val)
    (fun i j => by
      have h := pullbackSection_smul_map_eq q inf_le_right inf_le_left
        (by simpa only [pow_one] using (twistGenerator_right_eq_smul (k := k) 1 i j).symm)
        (W := q ⁻¹ᵁ (V i ⊓ V j)) le_rfl
      let W := q ⁻¹ᵁ (V i ⊓ V j)
      have hId : X.presheaf.map (homOfLE (le_rfl : W ≤ W)).op = 𝟙 _ := by
        change X.presheaf.map (𝟙 (Opposite.op W)) = 𝟙 _
        exact X.presheaf.map_id _
      rw [hId, ConcreteCategory.id_apply] at h
      exact h.symm)
    (fun i j => twistGenerator_right_eq_smul (k := k) b i j) x

end

end Fpt.MilneConstant
