import Fpt.References.MilneConstant.TateBoundedChartGeneration
import Nyll.AlgebraicCurves.Geometry.Sheaves.Projective.ProjPresentationLocallyQuasiFinite

/-! A chart-wise closed immersion criterion retaining the specified tensor power. -/

namespace Fpt.MilneConstant

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory MonObj Scheme Scheme.Modules
open ProjectiveSpace TopologicalSpace

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- If global sections of a fixed tensor power generate the rings of affine charts after
normalization by framing sections, that tensor power is very ample. -/
theorem isVeryAmple_tensorPow_of_chart_generation {X S : Scheme.{u}} (f : X ⟶ S)
    [IsAffine S] [IsProper f] (L : X.Modules) [L.IsInvertible] {I : Type u} [Finite I]
    (s : I → (𝟙_ X.Modules ⟶ L)) (U : I → X.Opens)
    (hU : ∀ i, (Modules.Hom.zeroLocus (s i)).support.compl = U i)
    (hcov : ⨆ i, U i = ⊤) (hUa : ∀ i, IsAffineOpen (U i))
    (hframe : ∀ i, IsFreeGenerator ((s i).app (U i) (unitSectionsEquiv (U i) 1)))
    (m : ℕ) (hm : 0 < m)
    (J : I → Type u) [∀ i, Finite (J i)] (v : ∀ i, J i → Γ(L.tensorPow m, ⊤))
    (hgen : ∀ i, Subring.closure
      (Set.range (f.appLE ⊤ (U i) le_top) ∪
        Set.range (normalizedSections (s i) (U i) (hframe i) m ∘ v i)) = ⊤) :
    IsVeryAmple f (L.tensorPow m) := by
  classical
  have := IsInvertible.sheafOfModules_isInvertible L
  let n : Type u := I ⊕ Σ i, J i
  let s' : n → Γ(L.tensorPow m, ⊤) := Sum.elim (fun i => tensorPowSectionOne (s i) m ⊤)
    (fun p => v p.1 p.2)
  let U' : n → X.Opens := Sum.elim U fun _ => ⊥
  have hs' (j : n) :
      IsFreeGenerator ((L.tensorPow m).presheaf.map (homOfLE (le_top : U' j ≤ ⊤)).op (s' j)) := by
    rcases j with i | p
    · change IsFreeGenerator ((L.tensorPow m).presheaf.map
        (homOfLE (le_top : U i ≤ ⊤)).op (tensorPowSectionOne (s i) m ⊤))
      rw [presheaf_map_tensorPowSectionOne]
      exact isFreeGenerator_tensorPowSectionOne _ (hframe i) _
    · exact isFreeGenerator_bot _
  have hcov' : ⨆ j, U' j = ⊤ :=
    eq_top_iff.mpr (hcov.ge.trans (iSup_le fun i => le_iSup U' (Sum.inl i)))
  let φ := homOfIsFreeGenerator s' U' hs' f hcov'
  have hφ : φ ≫ ℙ(n; S) ↘ S = f := homOfIsFreeGenerator_over s' U' hs' f hcov'
  have hp (i : I) : U i ≤ φ ⁻¹ᵁ standardOpen n S (Sum.inl i) :=
    le_preimage_standardOpen s' U' hs' f hcov' (Sum.inl i)
  have he (i : I) : φ ⁻¹ᵁ standardOpen n S (Sum.inl i) = U i := by
    refine le_antisymm ?_ (hp i)
    rw [← hU i]
    apply le_compl_support_zeroLocus_of_isFreeGenerator (s i) hm.ne'
    have h := isFreeGenerator_of_twistRestrict_iso (twistRestrictHom s' U' hs' f hcov')
      (twistRestrictHom_app_pullbackSection s' U' hs' f hcov') (Sum.inl i)
    simpa only [s', Sum.elim_inl, presheaf_map_tensorPowSectionOne] using h
  have hImm : IsImmersion φ := by
    refine IsZariskiLocalAtTarget.of_range_subset_iSup (fun i : I => standardOpen n S (Sum.inl i))
      ?_ fun i => ?_
    · rintro _ ⟨x, rfl⟩
      have hx : x ∈ ⨆ i, U i := by rw [hcov]; trivial
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
      exact Opens.mem_iSup.mpr ⟨i, hp i hi⟩
    · let D := standardOpen n S (Sum.inl i)
      have : IsAffine (U i).toScheme := hUa i
      have : IsAffine D.toScheme := isAffineOpen_standardOpen n S (Sum.inl i)
      let r := φ.appLE D (U i) (hp i)
      have hr : Function.Surjective r := by
        apply RingHom.range_eq_top.mp
        apply top_unique
        rw [← hgen i]
        apply Subring.closure_le.mpr
        rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩)
        · let π := ℙ(n; S) ↘ S
          have htop : D ≤ π ⁻¹ᵁ ⊤ := by simp
          refine ⟨π.appLE ⊤ D htop c, ?_⟩
          have hcomp : π.appLE ⊤ D htop ≫ r = f.appLE ⊤ (U i) le_top := by
            change π.appLE ⊤ D htop ≫ φ.appLE D (U i) (hp i) = _
            rw [Scheme.Hom.appLE_comp_appLE]
            have hc {q₁ q₂ : X ⟶ S} (h : q₁ = q₂) :
                q₁.appLE ⊤ (U i) le_top = q₂.appLE ⊤ (U i) le_top := by cases h; rfl
            exact hc hφ
          exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hcomp) c
        · refine ⟨coordRatio n S (Sum.inl i) (Sum.inr ⟨i, j⟩), ?_⟩
          change φ.appLE D (U i) (hp i) (coordRatio n S (Sum.inl i) (Sum.inr ⟨i, j⟩)) =
            normalizedSections (s i) (U i) (hframe i) m (v i j)
          have hratio := homOfIsFreeGenerator_appLE_coordRatio s' U' hs' f hcov'
            (Sum.inl i) (Sum.inr ⟨i, j⟩)
          change φ.appLE D (U i) (hp i) (coordRatio n S (Sum.inl i) (Sum.inr ⟨i, j⟩)) =
            sectionRatio s' U' hs' (Sum.inl i) (Sum.inr ⟨i, j⟩) at hratio
          rw [hratio]
          symm
          apply ((isFreeGenerator_tensorPowSectionOne (s i) (hframe i) m).coeff_eq_iff _ _).2
          let q : Γ(X, U i) := sectionRatio s' U' hs' (Sum.inl i) (Sum.inr ⟨i, j⟩)
          let res := (L.tensorPow m).presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op
          have hh : q • res (tensorPowSectionOne (s i) m ⊤) = res (v i j) :=
            sectionRatio_smul s' U' hs' (Sum.inl i) (Sum.inr ⟨i, j⟩)
          dsimp only [res] at hh
          rw [presheaf_map_tensorPowSectionOne] at hh
          exact hh
      have hclosed : IsClosedImmersion (φ.resLE D (U i) (hp i)) := by
        apply IsClosedImmersion.of_surjective_of_isAffine
        change Function.Surjective ((φ.resLE D (U i) (hp i)).app ⊤)
        rw [Scheme.Hom.resLE_app_top]
        exact ((ConcreteCategory.bijective_of_isIso (U i).topIso.inv).2.comp hr).comp
          (ConcreteCategory.bijective_of_isIso D.topIso.hom).2
      rw [← Scheme.Hom.resLE_eq_morphismRestrict,
        Scheme.Hom.resLE_congr φ (U := D) le_rfl rfl (he i) @IsImmersion]
      infer_instance
  have : IsProper (φ ≫ ℙ(n; S) ↘ S) := by rw [hφ]; infer_instance
  have : IsProper φ := IsProper.of_comp φ (ℙ(n; S) ↘ S)
  refine ⟨n, φ, inferInstance, (IsClosedImmersion.iff_isProper_and_mono φ).mpr
    ⟨inferInstance, inferInstance⟩, hφ, ?_⟩
  exact ⟨asIso (twistRestrictHom s' U' hs' f hcov')⟩

open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_ProjPresentation_locallyQuasiFinite_of_forall_exists_eq_sum_smul.AlgebraicGeometry.Scheme.Modules.SF in
attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem normalizedSections_generate_ring {k : Type u} [Field k]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {L : X.Modules} [L.IsInvertible] {N : ℕ}
    (P : L.ProjPresentation f N) [IsFinite P.toProj] (m : ℕ) (i : Fin (N + 1))
    {I : Type u} (v : I → Γ(L.tensorPow (m + 1), ⊤))
    (hspan :
      let Y := Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)
      let D := Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i)
      let U := ProjSpace.pullbackChart P.toProj i
      letI : Algebra Γ(Y, D) Γ(X, U) := (P.toProj.app D).hom.toAlgebra
      Submodule.span Γ(Y, D) (Set.range
        (normalizedSections (homOfGlobalSection L (P.σ i)) U
          (isFreeGenerator_projPresentation P i) (m + 1) ∘ v)) = ⊤) :
    let U := ProjSpace.pullbackChart P.toProj i
    let s := homOfGlobalSection L (P.σ i)
    let w : I ⊕ Fin (N + 1) → Γ(L.tensorPow (m + 1), ⊤) :=
      Sum.elim v (fun j => tmulSection (P.σ j) (tensorPowSectionOne s m ⊤))
    Subring.closure (Set.range (f.appLE ⊤ U le_top) ∪
      Set.range (normalizedSections s U (isFreeGenerator_projPresentation P i) (m + 1) ∘ w)) = ⊤ := by
  let G := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k
  let Y := Proj G
  let D : Y.Opens := Proj.basicOpen G (MvPolynomial.X i)
  let U := ProjSpace.pullbackChart P.toProj i
  let s := homOfGlobalSection L (P.σ i)
  let a := normalizedSections s U (isFreeGenerator_projPresentation P i) (m + 1)
  let w : I ⊕ Fin (N + 1) → Γ(L.tensorPow (m + 1), ⊤) :=
    Sum.elim v fun j => tmulSection (P.σ j) (tensorPowSectionOne s m ⊤)
  let T := Subring.closure (Set.range (f.appLE ⊤ U le_top) ∪ Set.range (a ∘ w))
  let inst : Algebra Γ(Y, D) Γ(X, U) := (P.toProj.app D).hom.toAlgebra
  have hD : IsAffineOpen D :=
    Proj.isAffineOpen_basicOpen G _ (MvPolynomial.isHomogeneous_X k i) one_pos
  have hU : IsAffineOpen U := hD.preimage P.toProj
  let c := chartRing P.toProj i U le_rfl
  have hc (r : HomogeneousLocalization.Away G (MvPolynomial.X i)) :
      c r = P.toProj.app D (Proj.awayToSection G (MvPolynomial.X i) r) := by
    change (Proj.awayToSection G (MvPolynomial.X i) ≫
      P.toProj.appLE D (P.toProj ⁻¹ᵁ D) le_rfl) r = _
    rw [Scheme.Hom.appLE_eq_app, CommRingCat.comp_apply]
  have hbase (r : HomogeneousLocalization.Away G (MvPolynomial.X i)) : c r ∈ T := by
    have hsurj : Function.Surjective (MvPolynomial.aeval (R := k) (ProjSpace.ratio k N i)) := by
      apply (AlgHom.range_eq_top _).mp
      rw [← Algebra.adjoin_range_eq_range_aeval, ProjSpace.adjoin_range_ratio]
    obtain ⟨p, rfl⟩ := hsurj r
    induction p using MvPolynomial.induction_on with
    | C r =>
        rw [MvPolynomial.aeval_C, show c (algebraMap k _ r) = algR f U r from
          chartRing_algebraMap f P.toProj i U le_rfl hU P.toProj_π r]
        exact Subring.subset_closure (Or.inl ⟨(Scheme.ΓSpecIso (.of k)).inv r, rfl⟩)
    | add p q hp hq => simpa only [map_add] using T.add_mem hp hq
    | mul_X p j hp =>
        rw [map_mul, map_mul, MvPolynomial.aeval_X]
        apply T.mul_mem hp
        rw [hc]
        change ProjSpace.frameUnit P.toProj i j ∈ T
        rw [← normalizedSections_projPresentation_tmulSection P i j m]
        exact Subring.subset_closure (Or.inr ⟨Sum.inr j, rfl⟩)
  change T = ⊤
  apply (Subring.eq_top_iff' _).mpr
  intro b
  have hb : b ∈ Submodule.span Γ(Y, D) (Set.range (a ∘ v)) := by rw [hspan]; trivial
  induction hb using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact Subring.subset_closure (Or.inr ⟨Sum.inl j, rfl⟩)
  | zero => exact T.zero_mem
  | add x y _ _ hx hy => exact T.add_mem hx hy
  | smul r x _ hx =>
      obtain ⟨r', hr'⟩ := (ConcreteCategory.bijective_of_isIso
        (Proj.basicOpenIsoAway G _ (MvPolynomial.isHomogeneous_X k i) one_pos).hom).2 r
      change Proj.awayToSection G (MvPolynomial.X i) r' = r at hr'
      rw [Algebra.smul_def, ← hr']
      let g : Γ(Y, D) →+* Γ(X, U) := (P.toProj.app D).hom
      change g (Proj.awayToSection G (MvPolynomial.X i) r') * x ∈ T
      have hcr : g (Proj.awayToSection G (MvPolynomial.X i) r') = c r' := (hc r').symm
      rw [hcr]
      exact T.mul_mem (hbase r') hx

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- A symmetric ample module with a finite projective presentation has every power above the
dimension very ample. -/
theorem isVeryAmple_tensorPow_of_finite_projPresentation_char_three {k : Type u}
    [Field k] [CharP k 3] (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    (L V : A.left.Modules) (hL : IsAmple A.hom L)
    (hsymm : Nonempty (overPullback ι[A] L ≅ L)) (e : L ⊗ V ≅ 𝟙_ A.left.Modules)
    {N : ℕ} (P : L.ProjPresentation A.hom N) [IsFinite P.toProj]
    (d m : ℕ) (hd : topologicalKrullDim A.left ≤ d) (hm : d < m) :
    IsVeryAmple A.hom (L.tensorPow m) := by
  have : L.IsInvertible := hL.isInvertible
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  let U := ProjSpace.pullbackChart P.toProj
  let s (i : Fin (N + 1)) := homOfGlobalSection L (P.σ i)
  have hUa (i) : IsAffineOpen (U i) :=
    (Proj.isAffineOpen_basicOpen _ _ (MvPolynomial.isHomogeneous_X k i) one_pos).preimage P.toProj
  have hcov : ⨆ i, U i = ⊤ := by
    apply Scheme.Hom.iSup_preimage_eq_top
    exact Proj.iSup_basicOpen_eq_top' _ (MvPolynomial.X : Fin (N + 1) → _)
      (fun i => ⟨1, MvPolynomial.isHomogeneous_X k i⟩)
      (MvPolynomial.adjoin_range_X_eq_top (Fin (N + 1)) k)
  classical
  choose I hI v hv using fun i => exists_finite_projPresentation_normalizedSections_span_char_three
    A L V hL hsymm e P d (m + 1) hd hm i
  let J (i : ULift.{u} (Fin (N + 1))) := I i.down ⊕ Fin (N + 1)
  let inst : ∀ i, Finite (J i) := fun i =>
    letI := hI i.down
    inferInstanceAs (Finite (I i.down ⊕ Fin (N + 1)))
  refine isVeryAmple_tensorPow_of_chart_generation A.hom L
    (s ∘ ULift.down) (U ∘ ULift.down)
    (fun i => compl_support_zeroLocus_projPresentation P i.down) ?_ (fun i => hUa i.down)
    (fun i => isFreeGenerator_projPresentation P i.down) (m + 1) (Nat.succ_pos m) J
    (fun i => Sum.elim (v i.down)
      (fun j => tmulSection (P.σ j) (tensorPowSectionOne (s i.down) m ⊤))) ?_
  · exact (Function.Surjective.iSup_comp ULift.down_surjective U).trans hcov
  intro i
  exact normalizedSections_generate_ring P m i.down (v i.down) (hv i.down)

/-- In characteristic three a symmetric ample module on a (g)-dimensional abelian variety has
a very ample positive power of exponent at most `3 * (g + 1)^2`. -/
theorem exists_bounded_veryAmple_tensorPow_char_three {k : Type u}
    [Field k] [CharP k 3] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (.of k))
    [GrpObj (Over.mk t)] [IsAbelianVariety (Over.mk t)]
    (L : X.Modules) (hL : IsAmple t L) (hsymm : Nonempty (overPullback ι[Over.mk t] L ≅ L)) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 3 * (IsAbelianVariety.dim (Over.mk t) + 1)^2 ∧
      IsVeryAmple t (L.tensorPow n) := by
  let A := Over.mk t
  let d := IsAbelianVariety.dim A
  have : IsProper t := inferInstanceAs (IsProper A.hom)
  obtain ⟨r, hr, hrbound, N, ⟨P⟩⟩ :=
    exists_bounded_projPresentation_symmetric_ample_char_three t L hL hsymm
  let B := L.tensorPow r
  have hB : IsAmple t B := hL.tensorPow hr
  have : IsFinite P.toProj := isFinite_projPresentation_of_isAmple t B hB P
  have : B.IsInvertible := hB.isInvertible
  obtain ⟨V, _, ⟨e⟩⟩ := exists_tensorObj_iso_unit B
  obtain ⟨a⟩ := hsymm
  obtain ⟨b⟩ := nonempty_pullback_tensorPow_iso (ι[A]).left L r
  have hpow (j : ℕ) : Nonempty ((overPullback ι[A] L).tensorPow j ≅ L.tensorPow j) := by
    induction j with
    | zero => exact ⟨Iso.refl _⟩
    | succ j ih =>
      obtain ⟨c⟩ := ih
      exact ⟨a ⊗ᵢ c⟩
  obtain ⟨c⟩ := hpow r
  have hsymmB : Nonempty (overPullback ι[A] B ≅ B) := ⟨b ≪≫ c⟩
  have hvery := isVeryAmple_tensorPow_of_finite_projPresentation_char_three
    A B V hB hsymmB e P d (d + 1) (IsAbelianVariety.topologicalKrullDim_eq A).le (Nat.lt_succ_self d)
  refine ⟨r * (d + 1), Nat.mul_pos hr (Nat.succ_pos d), ?_,
    hvery.of_iso (L.tensorPowMulIso r (d + 1)).symm⟩
  calc
    r * (d + 1) ≤ ((d + 1) * 3) * (d + 1) := Nat.mul_le_mul_right _ hrbound
    _ = 3 * (d + 1)^2 := by ring

end

end Fpt.MilneConstant

