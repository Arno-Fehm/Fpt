import Fpt.References.MilneConstant.TateKoszulEvaluation
import Fpt.References.MilneConstant.TateSectionKoszulCoefficients
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.OfAmple
import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceSecShiftTwistGradedModuleEquiv

/-! Uniform generation by the normalized sections on a finite projective chart. -/

namespace Fpt.MilneConstant

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory MonObj Scheme Scheme.Modules

universe u

noncomputable section

variable {X : Scheme.{u}} {L : X.Modules}

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Ratios of global sections of a tensor power by the corresponding power of a local frame. -/
def normalizedSections (s : 𝟙_ X.Modules ⟶ L) (U : X.Opens)
    (h : IsFreeGenerator (s.app U (unitSectionsEquiv U 1))) (m : ℕ) :
    Γ(L.tensorPow m, ⊤) →+ Γ(X, U) where
  toFun x := (isFreeGenerator_tensorPowSectionOne s h m).coeff
    ((L.tensorPow m).presheaf.map (homOfLE le_top).op x)
  map_zero' := by rw [map_zero, IsFreeGenerator.coeff_zero]
  map_add' x y := by rw [map_add, IsFreeGenerator.coeff_add]

private theorem span_normalizedSections_succ_le {k : Type u} [Field k] [CharP k 3]
    (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    (L V : A.left.Modules) (hL : IsAmple A.hom L)
    (hsymm : Nonempty (overPullback ι[A] L ≅ L)) (e : L ⊗ V ≅ 𝟙_ A.left.Modules)
    {N : ℕ} (P : L.ProjPresentation A.hom N) [IsFinite P.toProj]
    (d m : ℕ) (hd : topologicalKrullDim A.left ≤ d) (hm : d < m)
    (s : 𝟙_ A.left.Modules ⟶ L) (U : A.left.Opens)
    (h : IsFreeGenerator (s.app U (unitSectionsEquiv U 1)))
    (R : Type u) [CommRing R] [Algebra R Γ(A.left, U)]
    (hc : ∀ i, ∃ r : R, algebraMap R Γ(A.left, U) r =
      h.coeff ((homOfGlobalSection L (P.σ i)).app U (unitSectionsEquiv U 1))) :
    Submodule.span R (Set.range (normalizedSections s U h (m + 1))) ≤
      Submodule.span R (Set.range (normalizedSections s U h m)) := by
  let S := Submodule.span R (Set.range (normalizedSections s U h m))
  let Q := S.toAddSubgroup.comap (normalizedSections s U h (m + 1))
  have hQ : Q = ⊤ := by
    apply eq_top_of_sectionContractions_char_three A L V hL hsymm e P d m hd hm
    intro i x
    let a := (sectionContraction e (homOfGlobalSection L (P.σ i))).app (L.tensorPow (m + 1))
    let res := (homOfLE (le_top : U ≤ ⊤)).op
    let x' := (L.tensorPow (m + 1) ⊗ V).presheaf.map res x
    change (isFreeGenerator_tensorPowSectionOne s h (m + 1)).coeff
      ((L.tensorPow (m + 1)).presheaf.map res (a.app ⊤ x)) ∈ S
    rw [← Modules.Hom.app_presheaf_map]
    change (isFreeGenerator_tensorPowSectionOne s h (m + 1)).coeff (a.app U x') ∈ S
    dsimp only [a]
    rw [sectionContraction_coeff e _ s m U h]
    obtain ⟨r, hr⟩ := hc i
    rw [← hr]
    let c : (L.tensorPow (m + 1) ⊗ V) ⟶ L.tensorPow m :=
      (cancelSectionTensor e (L.tensorPow m)).hom
    have hc' : (isFreeGenerator_tensorPowSectionOne s h m).coeff (c.app U x') ∈ S := by
      apply Submodule.subset_span
      refine ⟨c.app ⊤ x, ?_⟩
      change (isFreeGenerator_tensorPowSectionOne s h m).coeff
        ((L.tensorPow m).presheaf.map res (c.app ⊤ x)) = _
      rw [← Modules.Hom.app_presheaf_map]
    change (algebraMap R Γ(A.left, U)) r *
      (isFreeGenerator_tensorPowSectionOne s h m).coeff (c.app U x') ∈ S
    simpa only [Algebra.smul_def] using S.smul_mem r hc'
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ Q := by rw [hQ]; trivial
  exact hx

/-- At every twist larger than the dimension, ratios of global sections by the framing
coordinate span the entire affine chart algebra over the base chart ring. -/
theorem span_normalizedSections_eq_top_char_three {k : Type u} [Field k] [CharP k 3]
    (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    (L V : A.left.Modules) (hL : IsAmple A.hom L)
    (hsymm : Nonempty (overPullback ι[A] L ≅ L)) (e : L ⊗ V ≅ 𝟙_ A.left.Modules)
    {N : ℕ} (P : L.ProjPresentation A.hom N) [IsFinite P.toProj]
    (d m : ℕ) (hd : topologicalKrullDim A.left ≤ d) (hm : d < m)
    (s : 𝟙_ A.left.Modules ⟶ L) (U : A.left.Opens)
    (h : IsFreeGenerator (s.app U (unitSectionsEquiv U 1)))
    (hU : (Modules.Hom.zeroLocus s).support.compl = U)
    (R : Type u) [CommRing R] [Algebra R Γ(A.left, U)]
    (hc : ∀ i, ∃ r : R, algebraMap R Γ(A.left, U) r =
      h.coeff ((homOfGlobalSection L (P.σ i)).app U (unitSectionsEquiv U 1))) :
    Submodule.span R (Set.range (normalizedSections s U h m)) = ⊤ := by
  have : IsProper A.hom := inferInstance
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : L.IsInvertible := hL.isInvertible
  have := IsInvertible.sheafOfModules_isInvertible L
  subst U
  have hle (l : ℕ) (hl : m ≤ l) :
      Submodule.span R (Set.range (normalizedSections s _ h l)) ≤
        Submodule.span R (Set.range (normalizedSections s _ h m)) := by
    induction l, hl using Nat.le_induction with
    | base => exact le_rfl
    | succ l hl ih =>
      exact (span_normalizedSections_succ_le A L V hL hsymm e P d l hd (hm.trans_le hl)
        s _ h R hc).trans ih
  apply top_unique
  intro x _
  obtain ⟨l, v, hv⟩ := exists_restrict_eq_smul_tensorPowSectionOne A.hom L s x
  apply hle (max l m) (le_max_right l m)
  apply Submodule.subset_span
  obtain ⟨w, hw⟩ := exists_restrict_eq_smul_tensorPowSectionOne_of_le s v hv (le_max_left l m)
  exact ⟨w, ((isFreeGenerator_tensorPowSectionOne s h _).coeff_eq_iff _ _).mpr hw.symm⟩

section ProjectiveChart

variable {k : Type u} [Field k] [L.IsInvertible] {t : X ⟶ Spec (.of k)} {N : ℕ}
  (P : L.ProjPresentation t N) [IsFinite P.toProj]

private abbrev coordChart (i : Fin (N + 1)) :=
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i)

omit [L.IsInvertible] in
private theorem affine_pullbackChart (i : Fin (N + 1)) :
    IsAffineOpen (ProjSpace.pullbackChart P.toProj i) :=
  (Proj.isAffineOpen_basicOpen _ _ (MvPolynomial.isHomogeneous_X k i) one_pos).preimage P.toProj

/-- A coordinate of a finite projective presentation frames its inverse chart. -/
theorem isFreeGenerator_projPresentation (i : Fin (N + 1)) :
    let U := ProjSpace.pullbackChart P.toProj i
    IsFreeGenerator ((homOfGlobalSection L (P.σ i)).app U (unitSectionsEquiv U 1)) := by
  let U := ProjSpace.pullbackChart P.toProj i
  change IsFreeGenerator ((homOfGlobalSection L (P.σ i)).app U (1 : Γ(X, U)))
  rw [homOfGlobalSection_app_one]
  exact isFreeGenerator_of_bijective_smul L (affine_pullbackChart P i) (P.frame i U le_rfl)

private theorem coeff_projPresentation (i j : Fin (N + 1)) :
    let U := ProjSpace.pullbackChart P.toProj i
    (isFreeGenerator_projPresentation P i).coeff
      ((homOfGlobalSection L (P.σ j)).app U (unitSectionsEquiv U 1)) =
        ProjSpace.frameUnit P.toProj i j := by
  let U := ProjSpace.pullbackChart P.toProj i
  apply ((isFreeGenerator_projPresentation P i).coeff_eq_iff _ _).2
  change ProjSpace.frameUnit P.toProj i j •
    (homOfGlobalSection L (P.σ i)).app U (1 : Γ(X, U)) =
      (homOfGlobalSection L (P.σ j)).app U (1 : Γ(X, U))
  rw [homOfGlobalSection_app_one, homOfGlobalSection_app_one]
  exact P.app_ratio_smul i j

/-- Every base coordinate ratio is also the ratio of a section of any positive tensor power. -/
theorem normalizedSections_projPresentation_tmulSection (i j : Fin (N + 1)) (m : ℕ) :
    let U := ProjSpace.pullbackChart P.toProj i
    let s := homOfGlobalSection L (P.σ i)
    normalizedSections s U (isFreeGenerator_projPresentation P i) (m + 1)
      (tmulSection (P.σ j) (tensorPowSectionOne s m ⊤)) = ProjSpace.frameUnit P.toProj i j := by
  let U := ProjSpace.pullbackChart P.toProj i
  let s := homOfGlobalSection L (P.σ i)
  let h := isFreeGenerator_projPresentation P i
  apply ((isFreeGenerator_tensorPowSectionOne s h (m + 1)).coeff_eq_iff _ _).2
  change ProjSpace.frameUnit P.toProj i j •
    (tensorPowSectionOne s (m + 1) U : Γ(L ⊗ L.tensorPow m, U)) =
      (L ⊗ L.tensorPow m).presheaf.map (homOfLE le_top).op
        (tmulSection (P.σ j) (tensorPowSectionOne s m ⊤))
  rw [tensorPowSectionOne_succ]
  change ProjSpace.frameUnit P.toProj i j •
    tmulSection (s.app U (unitSectionsEquiv U 1)) (tensorPowSectionOne s m U) = _
  rw [← smul_tmulSection, tmulSection_map, presheaf_map_tensorPowSectionOne]
  congr 1
  change ProjSpace.frameUnit P.toProj i j •
      (homOfGlobalSection L (P.σ i)).app U (1 : Γ(X, U)) = _
  rw [homOfGlobalSection_app_one]
  exact P.app_ratio_smul i j

/-- The inverse image of a projective chart is the nonvanishing locus of its coordinate. -/
theorem compl_support_zeroLocus_projPresentation (i : Fin (N + 1)) :
    (Modules.Hom.zeroLocus (homOfGlobalSection L (P.σ i))).support.compl =
      ProjSpace.pullbackChart P.toProj i := by
  have := IsInvertible.sheafOfModules_isInvertible L
  let U := ProjSpace.pullbackChart P.toProj
  let Z := (Modules.Hom.zeroLocus (homOfGlobalSection L (P.σ i))).support.compl
  have hcov : ⨆ j, U j = ⊤ := by
    apply Scheme.Hom.iSup_preimage_eq_top
    exact Proj.iSup_basicOpen_eq_top' _ (MvPolynomial.X : Fin (N + 1) → _)
      (fun j => ⟨1, MvPolynomial.isHomogeneous_X k j⟩)
      (MvPolynomial.adjoin_range_X_eq_top (Fin (N + 1)) k)
  have he (j) : U j ⊓ Z = U j ⊓ U i := by
    let W : X.affineOpens := ⟨U j, affine_pullbackChart P j⟩
    calc
      U j ⊓ Z = X.basicOpen ((isFreeGenerator_projPresentation P j).coeff
          ((homOfGlobalSection L (P.σ i)).app (U j) (unitSectionsEquiv (U j) 1))) :=
        (basicOpen_coeff_eq (homOfGlobalSection L (P.σ i)) W
          (isFreeGenerator_projPresentation P j)).symm
      _ = X.basicOpen (ProjSpace.frameUnit P.toProj j i) := by rw [coeff_projPresentation]
      _ = U j ⊓ U i := by
        open AlgebraicCurves.Geometry.Projective.Proofs
          ProjSpace_exists_sec_shift_twistGradedModule_equiv.AlgebraicGeometry.ProjSpace.GMSec in
        exact (inf_pullbackChart_eq_basicOpen P.toProj j i).symm
  change Z = U i
  calc
    Z = (⨆ j, U j) ⊓ Z := by rw [hcov, top_inf_eq]
    _ = ⨆ j, U j ⊓ Z := iSup_inf_eq U Z
    _ = ⨆ j, U j ⊓ U i := by simp only [he]
    _ = U i := by rw [← iSup_inf_eq, hcov, top_inf_eq]

end ProjectiveChart

/-- The degree-`m` ratios span the inverse chart algebra over the genuine projective
coordinate chart when `m` exceeds the dimension. -/
theorem span_projPresentation_normalizedSections_eq_top_char_three {k : Type u}
    [Field k] [CharP k 3] (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    (L V : A.left.Modules) (hL : IsAmple A.hom L)
    (hsymm : Nonempty (overPullback ι[A] L ≅ L)) (e : L ⊗ V ≅ 𝟙_ A.left.Modules)
    [L.IsInvertible] {N : ℕ} (P : L.ProjPresentation A.hom N) [IsFinite P.toProj]
    (d m : ℕ) (hd : topologicalKrullDim A.left ≤ d) (hm : d < m) (i : Fin (N + 1)) :
    let Y := Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)
    let D := coordChart (k := k) i
    let U := ProjSpace.pullbackChart P.toProj i
    letI : Algebra Γ(Y, D) Γ(A.left, U) := (P.toProj.app D).hom.toAlgebra
    Submodule.span Γ(Y, D)
      (Set.range (normalizedSections (homOfGlobalSection L (P.σ i)) U
        (isFreeGenerator_projPresentation P i) m)) = ⊤ := by
  let Y := Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)
  let D : Y.Opens := coordChart (k := k) i
  let U := ProjSpace.pullbackChart P.toProj i
  let inst : Algebra Γ(Y, D) Γ(A.left, U) := (P.toProj.app D).hom.toAlgebra
  apply span_normalizedSections_eq_top_char_three A L V hL hsymm e P d m hd hm
    (homOfGlobalSection L (P.σ i)) U (isFreeGenerator_projPresentation P i)
    (compl_support_zeroLocus_projPresentation P i)
  intro j
  exact ⟨Proj.awayToSection _ (MvPolynomial.X i) (ProjSpace.ratio k N i j),
    (coeff_projPresentation P i j).symm⟩

/-- Finitely many degree-`m` ratios generate the module on each finite projective chart. -/
theorem exists_finite_projPresentation_normalizedSections_span_char_three {k : Type u}
    [Field k] [CharP k 3] (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    (L V : A.left.Modules) (hL : IsAmple A.hom L)
    (hsymm : Nonempty (overPullback ι[A] L ≅ L)) (e : L ⊗ V ≅ 𝟙_ A.left.Modules)
    [L.IsInvertible] {N : ℕ} (P : L.ProjPresentation A.hom N) [IsFinite P.toProj]
    (d m : ℕ) (hd : topologicalKrullDim A.left ≤ d) (hm : d < m) (i : Fin (N + 1)) :
    let Y := Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)
    let D := coordChart (k := k) i
    let U := ProjSpace.pullbackChart P.toProj i
    letI : Algebra Γ(Y, D) Γ(A.left, U) := (P.toProj.app D).hom.toAlgebra
    ∃ (I : Type u) (_ : Finite I) (v : I → Γ(L.tensorPow m, ⊤)),
      Submodule.span Γ(Y, D) (Set.range
        (normalizedSections (homOfGlobalSection L (P.σ i)) U
          (isFreeGenerator_projPresentation P i) m ∘ v)) = ⊤ := by
  let Y := Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)
  let D : Y.Opens := coordChart (k := k) i
  let U := ProjSpace.pullbackChart P.toProj i
  let R := Γ(Y, D)
  let B := Γ(A.left, U)
  let inst : Algebra R B := (P.toProj.app D).hom.toAlgebra
  let a := normalizedSections (homOfGlobalSection L (P.σ i)) U (isFreeGenerator_projPresentation P i) m
  have hf : Module.Finite R B :=
    P.toProj.finite_app D (Proj.isAffineOpen_basicOpen _ _ (MvPolynomial.isHomogeneous_X k i) one_pos)
  have he : Submodule.span R (Set.range a) = ⊤ :=
    span_projPresentation_normalizedSections_eq_top_char_three A L V hL hsymm e P d m hd hm i
  have hfg : (Submodule.span R (Set.range a)).FG := he.symm ▸ hf.fg_top
  obtain ⟨S, hS, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range a)).mp hfg
  choose v hv using fun b : S => hS b.property
  refine ⟨S, inferInstance, v, ?_⟩
  have hrange : Set.range (a ∘ v) = (S : Set B) := by
    ext b
    constructor
    · rintro ⟨b', rfl⟩
      change a (v b') ∈ S
      rw [hv]
      exact b'.property
    · intro hb
      exact ⟨⟨b, hb⟩, hv ⟨b, hb⟩⟩
  exact (congrArg (Submodule.span R) hrange).trans (hspan.symm.trans he)

end

end Fpt.MilneConstant

