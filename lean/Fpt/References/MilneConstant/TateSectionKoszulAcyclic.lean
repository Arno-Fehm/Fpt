import Fpt.References.MilneConstant.TateKoszulCones
import Fpt.References.MilneConstant.TateProjPresentationFinite
import WeilConjectures.AlgebraicGeometry.Modules.SectionAvoidance
import WeilConjectures.AlgebraicGeometry.Modules.InvertibleSections

/-! Line-valued Koszul cones of the sections of a finite projective presentation. -/

namespace Fpt.MilneConstant

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory TopologicalSpace Scheme
open Scheme.Modules HomologicalComplex

universe u

noncomputable section

variable {X : Scheme.{u}} {L V : X.Modules}

private def sectionContractionMap (e : L ⊗ V ≅ 𝟙_ X.Modules) (s : 𝟙_ X.Modules ⟶ L) :
    V ⟶ 𝟙_ X.Modules := (λ_ V).inv ≫ (s ▷ V) ≫ e.hom

/-- Multiplication by a section of `L`, after tensoring by a tensor inverse `V` of `L`. -/
def sectionContraction (e : L ⊗ V ≅ 𝟙_ X.Modules) (s : 𝟙_ X.Modules ⟶ L) :
    tensorRight V ⟶ 𝟭 X.Modules where
  app M := M ◁ sectionContractionMap e s ≫ (ρ_ M).hom
  naturality {M N} f := by
    change (f ▷ V) ≫ N ◁ sectionContractionMap e s ≫ (ρ_ N).hom =
      (M ◁ sectionContractionMap e s ≫ (ρ_ M).hom) ≫ f
    rw [← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]

private theorem isIso_restrict_sectionContraction_of_frame (e : L ⊗ V ≅ 𝟙_ X.Modules)
    (s : 𝟙_ X.Modules ⟶ L) {W : X.Opens}
    (hs : IsFreeGenerator (s.app W (unitSectionsEquiv W 1))) (M : X.Modules) :
    IsIso ((restrictFunctor W.ι).map ((sectionContraction e s).app M)) := by
  let F := Scheme.Modules.pullback W.ι
  let r := restrictFunctorIsoPullback W.ι
  have : IsIso ((restrictFunctor W.ι).map s) := isIso_restrictFunctor_map_of_isFreeGenerator s hs
  have : IsIso (F.map s) := by rw [← NatIso.naturality_1 r s]; infer_instance
  have : IsIso (F.map (s ▷ V)) := by
    rw [Functor.Monoidal.map_whiskerRight]
    infer_instance
  have : IsIso (F.map (sectionContractionMap e s)) := by
    simp only [sectionContractionMap, Functor.map_comp]
    infer_instance
  have : IsIso (F.map ((sectionContraction e s).app M)) := by
    simp only [sectionContraction, Functor.map_comp, Functor.Monoidal.map_whiskerLeft]
    infer_instance
  rw [← NatIso.naturality_1 r.symm ((sectionContraction e s).app M)]
  infer_instance

private theorem isZero_of_restrict_cover {ι : Type*} (W : ι → X.Opens) (hW : ⨆ i, W i = ⊤)
    (M : X.Modules) (h : ∀ i, IsZero (M.restrict (W i).ι)) : IsZero M := by
  apply (isZero_iff_forall_subsingleton M).2
  intro U
  refine ⟨fun a b => ?_⟩
  apply TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, M.isSheaf⟩ (fun i => U ⊓ W i) U
    (fun i => homOfLE inf_le_left)
  · rw [← inf_iSup_eq, hW, inf_top_eq]
  · intro i
    exact ((isZero_restrict_iff M (W i)).1 (h i) (U ⊓ W i) inf_le_right).elim _ _

private theorem acyclic_of_restrict_cover {ι : Type*} (W : ι → X.Opens) (hW : ⨆ i, W i = ⊤)
    (K : CochainComplex X.Modules ℤ)
    (h : ∀ i, (((restrictFunctor (W i).ι).mapHomologicalComplex (.up ℤ)).obj K).Acyclic) :
    K.Acyclic := by
  intro n
  apply (exactAt_iff_isZero_homology K n).2
  apply isZero_of_restrict_cover W hW
  intro i
  let F := restrictFunctor (W i).ι
  have hzero := (exactAt_iff_isZero_homology ((F.mapHomologicalComplex (.up ℤ)).obj K) n).1 (h i n)
  exact hzero.of_iso (ShortComplex.mapHomologyIso (K.sc n) F).symm

/-- The Koszul cones of line-bundle sections which frame an open cover are acyclic. -/
theorem acyclic_sectionKoszulCones (e : L ⊗ V ≅ 𝟙_ X.Modules) {r : ℕ}
    (s : Fin r → (𝟙_ X.Modules ⟶ L)) (W : Fin r → X.Opens) (hW : ⨆ i, W i = ⊤)
    (hframe : ∀ i, IsFreeGenerator ((s i).app (W i) (unitSectionsEquiv (W i) 1)))
    (K : CochainComplex X.Modules ℤ) :
    (koszulCones (tensorRight V) (List.ofFn fun i => sectionContraction e (s i)) K).Acyclic := by
  apply acyclic_of_restrict_cover W hW
  intro i
  apply acyclic_map_koszulCones_of_mem_iso _ _ _ _ (sectionContraction e (s i))
  · exact List.mem_ofFn.mpr ⟨i, rfl⟩
  · intro M
    exact isIso_restrict_sectionContraction_of_frame e (s i) (hframe i) M

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The sections of a finite projective presentation give an acyclic Koszul complex.
The inverse coordinate charts are affine, so the presentation's bijective section maps
give free generators there. -/
theorem acyclic_koszulCones_of_finite_projPresentation {k : Type u} [Field k]
    {t : X ⟶ Spec (.of k)} [L.IsInvertible] {N : ℕ} (P : L.ProjPresentation t N)
    [IsFinite P.toProj] (e : L ⊗ V ≅ 𝟙_ X.Modules) (K : CochainComplex X.Modules ℤ) :
    (koszulCones (tensorRight V)
      (List.ofFn fun i => sectionContraction e (homOfGlobalSection L (P.σ i))) K).Acyclic := by
  let grading := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k
  let D (i : Fin (N + 1)) := Proj.basicOpen grading (MvPolynomial.X i)
  let W (i : Fin (N + 1)) := P.toProj ⁻¹ᵁ D i
  have hD : ⨆ i, D i = ⊤ := Proj.iSup_basicOpen_eq_top' grading
    (MvPolynomial.X : Fin (N + 1) → MvPolynomial (Fin (N + 1)) k)
    (fun i => ⟨1, MvPolynomial.isHomogeneous_X k i⟩)
    (MvPolynomial.adjoin_range_X_eq_top (Fin (N + 1)) k)
  have hW : ⨆ i, W i = ⊤ := Scheme.Hom.iSup_preimage_eq_top _ hD
  apply acyclic_sectionKoszulCones e _ W hW
  intro i
  have hDi : IsAffineOpen (D i) := Proj.isAffineOpen_basicOpen grading (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X k i) one_pos
  have hf := isFreeGenerator_of_bijective_smul L (hDi.preimage P.toProj) (P.frame i (W i) le_rfl)
  change IsFreeGenerator ((homOfGlobalSection L (P.σ i)).app (W i) (1 : Γ(X, W i)))
  rw [homOfGlobalSection_app_one]
  exact hf

end
end Fpt.MilneConstant
