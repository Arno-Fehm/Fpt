import Fpt.References.MilneConstant.ThetaGaloisChosenHom
import Fpt.References.MilneConstant.ThetaGroundOverlapDescent
import Fpt.References.MilneConstant.ThetaOverlapIsoNormalization
import Fpt.References.MilneConstant.ThetaTripleScalarProjection

/-! Descent of a geometric linearization whose overlap isomorphism is
semilinear-equivariant. -/

namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules

universe u
noncomputable section
set_option quotPrecheck false

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsGalois k K]
  {X Y X' Y' : Scheme.{u}}
  (f : X ⟶ Y) (f' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
  (square : a ≫ f = f' ≫ b)
  (s : ChosenPullback f f) (s' : ChosenPullback f' f')
  (t : ChosenPullback₃ s s s) (t' : ChosenPullback₃ s' s' s')
  (x : X ⟶ Spec (.of k)) (x' : X' ⟶ Spec (.of K))
  (δ : s'.pullback ⟶ s.pullback)
  (h₁ : s'.p₁ ≫ a = δ ≫ s.p₁) (h₂ : s'.p₂ ≫ a = δ ≫ s.p₂)
  (L : X.Modules)

local notation "pb" => Scheme.Modules.pullback
local notation "β" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "D" => Over.mk (s.p₁ ≫ x)
local notation "M₁" => (pb s.p₁).obj L
local notation "M₂" => (pb s.p₂).obj L
local notation "L'" => (pb a).obj L
local notation "c₁" => overlapProjectionComparison a L s.p₁ s'.p₁ δ h₁
local notation "c₂" => overlapProjectionComparison a L s.p₂ s'.p₂ δ h₂

/-- The isomorphism between the pullbacks of the arithmetic modules,
expressed on the canonical scalar-base-change model. -/
def geometricOverlapCanonicalIso
    (hδ : IsPullback δ (s'.p₁ ≫ x') (s.p₁ ≫ x) β)
    (e : (pb s'.p₁).obj L' ≅ (pb s'.p₂).obj L') :
    (pb (baseChangeFst (S := K) (s.p₁ ≫ x))).obj M₁ ≅
      (pb (baseChangeFst (S := K) (s.p₁ ≫ x))).obj M₂ :=
  normalizeChosenPullback (baseChangeFst (S := K) (s.p₁ ≫ x)) δ hδ.isoPullback.symm
    hδ.isoPullback_inv_fst ((c₁).symm ≪≫ e ≪≫ c₂)

private theorem scalarCoverProperties {U V : Scheme.{u}} (p : U ⟶ V)
    (j : U ⟶ Spec (.of K)) (v : V ⟶ Spec (.of k))
    (h : IsPullback p j v β) : IsAffineHom p ∧ Flat p ∧ Surjective p := by
  have ff : Flat β ∧ Surjective β := (flat_and_surjective_SpecMap_iff _).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  exact ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @IsAffineHom) (self := isAffineHom_isStableUnderBaseChange) h.flip (isAffineHom_of_isAffine β),
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat) h.flip ff.1,
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective) h.flip ff.2⟩

include square in
set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The semilinear invariance of the actual geometric overlap isomorphism
descends the kernel linearization, including the unit and composition laws. -/
theorem nonempty_overlapLinearization_of_galoisCompatible
    [L.IsInvertible] [CompactSpace s.pullback] [IsSeparated (s.p₁ ≫ x)]
    (ha : IsPullback a x' x β)
    (hδ : IsPullback δ (s'.p₁ ≫ x') (s.p₁ ≫ x) β)
    (geom : OverlapLinearization f' s' t' L')
    (compatible : ∀ σ : K ≃ₐ[k] K,
      (pb (geometricGaloisSchemeMap D σ)).map
          (geometricOverlapCanonicalIso f f' a s s' x x' δ h₁ h₂ L hδ geom.iso).hom ≫
        (geometricGaloisSchemeMap_lineBundleIso D σ M₂).hom =
      (geometricGaloisSchemeMap_lineBundleIso D σ M₁).hom ≫
        (geometricOverlapCanonicalIso f f' a s s' x x' δ h₁ h₂ L hδ geom.iso).hom) :
    Nonempty (OverlapLinearization f s t L) := by
  let : CompactSpace (D).left := ‹CompactSpace s.pullback›
  let : IsSeparated (D).hom := ‹IsSeparated (s.p₁ ≫ x)›
  obtain ⟨e, he, _⟩ := existsUnique_lineBundle_iso_of_galoisInvariant_chosen D δ
    hδ.isoPullback.symm hδ.isoPullback_inv_fst M₁ M₂ ((c₁).symm ≪≫ geom.iso ≪≫ c₂) compatible
  obtain ⟨r, hr, r₁, r₂, r₃, r₀⟩ :=
    exists_tripleScalarProjection s s' t t' a b square δ h₁ h₂ x x' β ha hδ
  have ap := scalarCoverProperties a x' x ha
  let : IsAffineHom a := ap.1
  let : Flat a := ap.2.1
  let : Surjective a := ap.2.2
  have rp := scalarCoverProperties r (t'.p₁ ≫ x') (t.p₁ ≫ x) hr
  let : IsAffineHom r := rp.1
  let : Flat r := rp.2.1
  let : Surjective r := rp.2.2
  refine nonempty_overlapLinearization_of_geometric f f' a b square s s' t t' L
    r r₁ r₂ r₃ r₀ e geom ?_
  have hrel := relativeOverlapTransition_eq_projectionComparisons f f' a b square s s' δ h₁ h₂ L e.hom
  refine Eq.trans ?_ hrel.symm
  have hh : (pb δ).map e.hom = (c₁).inv ≫ geom.iso.hom ≫ (c₂).hom := congrArg Iso.hom he
  have hh' := congrArg (fun z => (c₁).hom ≫ z ≫ (c₂).inv) hh
  have hc : (c₁).hom ≫ ((c₁).inv ≫ geom.iso.hom ≫ (c₂).hom) ≫ (c₂).inv = geom.iso.hom := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  exact hc.symm.trans hh'.symm

end
end Fpt.MilneConstant.TateGraph
