import Fpt.References.MilneConstant.ThetaGaloisInvariantUnitHom
import Fpt.References.MilneConstant.ThetaSemilinearHomTensor
import Fpt.References.MilneConstant.ThetaHomDescent
import WeilConjectures.AlgebraicGeometry.Modules.ProjectionFormula

/-! Descent of morphisms between line bundles from Galois invariance. -/

namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory Scheme.Modules

universe u
noncomputable section
set_option quotPrecheck false

private def tensorLeftEquivalence {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] (T M : C) (d : T ⊗ M ≅ 𝟙_ C) : C ≌ C := by
  let unit : tensorLeft (𝟙_ C) ≅ 𝟭 C :=
    NatIso.ofComponents (fun Q => λ_ Q) (fun f => leftUnitor_naturality f)
  let d' : M ⊗ T ≅ 𝟙_ C := β_ M T ≪≫ d
  exact CategoryTheory.Equivalence.mk (tensorLeft T) (tensorLeft M)
    ((tensorLeftTensor M T).symm ≪≫ (tensoringLeft C).mapIso d' ≪≫ unit).symm
    ((tensorLeftTensor T M).symm ≪≫ (tensoringLeft C).mapIso d ≪≫ unit)

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsGalois k K]
  (A : Over (Spec (.of k))) [CompactSpace A.left] [IsSeparated A.hom]

local notation "p" => baseChangeFst (S := K) A.hom
local notation "F" => Scheme.Modules.pullback p
local notation "μ" => Functor.Monoidal.μIso

omit [CompactSpace A.left] [IsSeparated A.hom] in
private theorem scalarPullback_isFaithfullyFlatAffine :
    IsAffineHom p ∧ Flat p ∧ Surjective p := by
  let β := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have ff : Flat β ∧ Surjective β := (flat_and_surjective_SpecMap_iff _).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  let h := (IsPullback.of_hasPullback A.hom β).flip
  exact ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @IsAffineHom) (self := isAffineHom_isStableUnderBaseChange) h (isAffineHom_of_isAffine β),
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat) h ff.1,
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective) h ff.2⟩

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A morphism between the pulled-back line bundles descends if it
intertwines their semilinear Galois linearizations. The extension can
be the algebraic closure of a perfect field. -/
theorem existsUnique_lineBundle_hom_of_galoisInvariant
    (M N : A.left.Modules) [M.IsInvertible] [N.IsInvertible]
    (a : (F).obj M ⟶ (F).obj N)
    (compatible : ∀ σ : K ≃ₐ[k] K,
      (Scheme.Modules.pullback (geometricGaloisSchemeMap A σ)).map a ≫
        (geometricGaloisSchemeMap_lineBundleIso A σ N).hom =
      (geometricGaloisSchemeMap_lineBundleIso A σ M).hom ≫ a) :
    ∃! b : M ⟶ N, (F).map b = a := by
  let T := dual M
  let d : T ⊗ M ≅ 𝟙_ A.left.Modules := β_ T M ≪≫ asIso (dualEvaluation M)
  let dₖ : (F).obj T ⊗ (F).obj M ≅ 𝟙_ (baseChangedScheme (S := K) A.hom).Modules :=
    μ F T M ≪≫ (F).mapIso d ≪≫ pullbackObjUnitIso p
  let : (tensorLeft T).IsEquivalence :=
    inferInstanceAs ((tensorLeftEquivalence T M d).functor.IsEquivalence)
  let : (tensorLeft ((F).obj T)).IsEquivalence :=
    inferInstanceAs ((tensorLeftEquivalence ((F).obj T) ((F).obj M) dₖ).functor.IsEquivalence)
  let b₀ : 𝟙_ A.left.Modules ⟶ T ⊗ M := d.inv
  let s₀ := (pullbackObjUnitIso p).inv ≫ (F).map b₀
  let z := liftedTensorHom p T a
  let s := s₀ ≫ z
  have hs (σ : K ≃ₐ[k] K) :
      (pullbackObjUnitIso (geometricGaloisSchemeMap A σ)).inv ≫
        (Scheme.Modules.pullback (geometricGaloisSchemeMap A σ)).map s ≫
          (geometricGaloisSchemeMap_lineBundleIso A σ (T ⊗ N)).hom = s := by
    let g := geometricGaloisSchemeMap A σ
    let w := geometricGaloisSchemeMap_fst A σ
    let G := Scheme.Modules.pullback g
    have h₀ : (pullbackObjUnitIso g).inv ≫ (G).map s₀ ≫
        (geometricGaloisSchemeMap_lineBundleIso A σ (T ⊗ M)).hom = s₀ :=
      pulled_unitHom_semilinear p g w (T ⊗ M) b₀
    have hz : (G).map z ≫ (geometricGaloisSchemeMap_lineBundleIso A σ (T ⊗ N)).hom =
        (geometricGaloisSchemeMap_lineBundleIso A σ (T ⊗ M)).hom ≫ z :=
      liftedTensorHom_semilinear p g w T a (compatible σ)
    simp only [s, Functor.map_comp, Category.assoc]
    rw [hz]
    simpa only [Category.assoc] using congrArg (· ≫ z) h₀
  obtain ⟨t, ht, _⟩ := existsUnique_unitHom_of_galoisInvariant A (T ⊗ N) s hs
  let b : M ⟶ N := (tensorLeft T).preimage (d.hom ≫ t)
  have hb : (𝟙 T ⊗ₘ b) = d.hom ≫ t :=
    (id_tensorHom T b).trans (Functor.map_preimage (tensorLeft T) (d.hom ≫ t))
  have hlt : liftedTensorHom p T ((F).map b) = (F).map (d.hom ≫ t) :=
    (liftedTensorHom_map p T b).trans (congrArg (F).map hb)
  have hp : s₀ ≫ (F).map d.hom = (pullbackObjUnitIso p).inv := by
    have h : (F).map d.inv ≫ (F).map d.hom = 𝟙 _ :=
      ((F).map_comp d.inv d.hom).symm.trans
        ((congrArg (F).map d.inv_hom_id).trans ((F).map_id _))
    exact (Category.assoc _ _ _).trans
      ((congrArg ((pullbackObjUnitIso p).inv ≫ ·) h).trans (Category.comp_id _))
  have hx : s₀ ≫ liftedTensorHom p T ((F).map b) = s₀ ≫ liftedTensorHom p T a := by
    calc
      _ = s₀ ≫ (F).map (d.hom ≫ t) := congrArg (s₀ ≫ ·) hlt
      _ = s₀ ≫ (F).map d.hom ≫ (F).map t := congrArg (s₀ ≫ ·) ((F).map_comp d.hom t)
      _ = (s₀ ≫ (F).map d.hom) ≫ (F).map t := (Category.assoc _ _ _).symm
      _ = (pullbackObjUnitIso p).inv ≫ (F).map t := congrArg (· ≫ (F).map t) hp
      _ = _ := ht
  have htensor := (cancel_epi s₀).mp hx
  have hmaps : (𝟙 ((F).obj T) ⊗ₘ (F).map b) = (𝟙 ((F).obj T) ⊗ₘ a) := by
    have h := congrArg (fun c => (μ F T M).hom ≫ c ≫ (μ F T N).inv) htensor
    simpa only [liftedTensorHom, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
      Category.comp_id] using h
  have bMap : (F).map b = a := by
    apply (tensorLeft ((F).obj T)).map_injective
    exact (id_tensorHom _ _).symm.trans (hmaps.trans (id_tensorHom _ _))
  have fp := scalarPullback_isFaithfullyFlatAffine (K := K) A
  let : IsAffineHom p := fp.1
  let : Flat p := fp.2.1
  let : Surjective p := fp.2.2
  refine ⟨b, bMap, fun c hc => ?_⟩
  exact lineBundle_pullback_map_injective p M N (hc.trans bMap.symm)

set_option maxHeartbeats 1500000 in
/-- A semilinear-compatible isomorphism between pulled-back line bundles
descends together with its inverse. -/
theorem existsUnique_lineBundle_iso_of_galoisInvariant
    (M N : A.left.Modules) [M.IsInvertible] [N.IsInvertible]
    (a : (F).obj M ≅ (F).obj N)
    (compatible : ∀ σ : K ≃ₐ[k] K,
      (Scheme.Modules.pullback (geometricGaloisSchemeMap A σ)).map a.hom ≫
        (geometricGaloisSchemeMap_lineBundleIso A σ N).hom =
      (geometricGaloisSchemeMap_lineBundleIso A σ M).hom ≫ a.hom) :
    ∃! b : M ≅ N, (F).mapIso b = a := by
  have invCompatible (σ : K ≃ₐ[k] K) :
      (Scheme.Modules.pullback (geometricGaloisSchemeMap A σ)).map a.inv ≫
        (geometricGaloisSchemeMap_lineBundleIso A σ M).hom =
      (geometricGaloisSchemeMap_lineBundleIso A σ N).hom ≫ a.inv := by
    apply (cancel_mono a.hom).mp
    let G := Scheme.Modules.pullback (geometricGaloisSchemeMap A σ)
    let C₁ := geometricGaloisSchemeMap_lineBundleIso A σ M
    let C₂ := geometricGaloisSchemeMap_lineBundleIso A σ N
    have h₀ : (G).map a.inv ≫ (G).map a.hom = 𝟙 _ :=
      ((G).map_comp a.inv a.hom).symm.trans
        ((congrArg (G).map a.inv_hom_id).trans ((G).map_id _))
    have hc : C₁.hom ≫ a.hom = (G).map a.hom ≫ C₂.hom := (compatible σ).symm
    have h₁ : ((G).map a.inv ≫ C₁.hom) ≫ a.hom = C₂.hom :=
      (Category.assoc _ _ _).trans ((congrArg ((G).map a.inv ≫ ·) hc).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ C₂.hom) h₀).trans (Category.id_comp _))))
    have h₂ : (C₂.hom ≫ a.inv) ≫ a.hom = C₂.hom :=
      (Category.assoc _ _ _).trans
        ((congrArg (C₂.hom ≫ ·) a.inv_hom_id).trans (Category.comp_id _))
    exact h₁.trans h₂.symm
  obtain ⟨b, hb, unique⟩ := existsUnique_lineBundle_hom_of_galoisInvariant A M N a.hom compatible
  obtain ⟨c, hc, _⟩ := existsUnique_lineBundle_hom_of_galoisInvariant A N M a.inv invCompatible
  have fp := scalarPullback_isFaithfullyFlatAffine (K := K) A
  let : IsAffineHom p := fp.1
  let : Flat p := fp.2.1
  let : Surjective p := fp.2.2
  let iso : M ≅ N :=
    { hom := b
      inv := c
      hom_inv_id := by
        apply lineBundle_pullback_map_injective p M M
        rw [Functor.map_comp, hb, hc, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
      inv_hom_id := by
        apply lineBundle_pullback_map_injective p N N
        rw [Functor.map_comp, hb, hc, Iso.inv_hom_id, CategoryTheory.Functor.map_id] }
  refine ⟨iso, Iso.ext hb, fun d hd => Iso.ext ?_⟩
  exact unique d.hom (congrArg Iso.hom hd)

end
end Fpt.MilneConstant.TateGraph
