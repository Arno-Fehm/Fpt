import Fpt.References.MilneConstant.ProjectiveSectionFibers

/-! Linear relations from covering sections without common zeros. -/

namespace Fpt.MilneConstant

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory TopologicalSpace Scheme
open Scheme.Modules MonObj
open scoped TensorProduct

universe u

noncomputable section

/-- The coefficient of a difference of two pulled-back sections is a local frame where the
corresponding function is invertible. -/
private theorem isFreeGenerator_sub_smul {X Y : Scheme.{u}} (p : Y ⟶ X) {L : X.Modules}
    (s s' s₀ : Γ(L, ⊤)) (W : X.Opens)
    (hW : IsFreeGenerator (L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s))
    (ρ' ρ₀ : Γ(X, W))
    (h' : L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s' =
      ρ' • L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s)
    (h₀ : L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s₀ =
      ρ₀ • L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s)
    (g : Γ(Y, ⊤)ˣ) (c : Γ(Y, ⊤)) (D : Y.Opens) (hD : D ≤ p ⁻¹ᵁ W)
    (hu : IsUnit (Y.presheaf.map (homOfLE hD).op
      (p.app W ρ' - Y.presheaf.map (homOfLE (le_top : p ⁻¹ᵁ W ≤ ⊤)).op c * p.app W ρ₀))) :
    IsFreeGenerator (((Scheme.Modules.pullback p).obj L).presheaf.map
      (homOfLE (le_top : D ≤ ⊤)).op
      ((g : Γ(Y, ⊤)) • pullbackTop p s' - c • ((g : Γ(Y, ⊤)) • pullbackTop p s₀))) := by
  let P := (Scheme.Modules.pullback p).obj L
  let φ : Modules.unit X ⟶ L := homOfGlobalSection L s
  have hφ : IsFreeGenerator (φ.app W (1 : Γ(X, W))) := by
    rw [homOfGlobalSection_app_one]; exact hW
  have : IsIso ((restrictFunctor W.ι).map φ) := isIso_restrictFunctor_map_of_isFreeGenerator φ hφ
  have hf := isFreeGenerator_pullbackSection (g := p) φ (U := W)
  rw [homOfGlobalSection_app_one, Modules.presheaf_map_id_apply] at hf
  have hfD := hf.map hD
  rw [presheaf_map_homOfLE_map_homOfLE] at hfD
  have e' := presheaf_map_homOfLE_eq_smul _ hD (pullbackSection_map_eq_smul p le_top h')
  have e₀ := presheaf_map_homOfLE_eq_smul _ hD (pullbackSection_map_eq_smul p le_top h₀)
  let r : Γ(Y, ⊤) → Γ(Y, D) := Y.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op
  let u := Y.presheaf.map (homOfLE hD).op
      (p.app W ρ' - Y.presheaf.map (homOfLE (le_top : p ⁻¹ᵁ W ≤ ⊤)).op c * p.app W ρ₀)
  have hg : IsUnit (r g) := g.isUnit.map (Y.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op).hom
  have huu : IsUnit (r g * u) := hg.mul hu
  have key := hfD.units_smul huu.unit
  have hc : Y.presheaf.map (homOfLE hD).op
      (Y.presheaf.map (homOfLE (le_top : p ⁻¹ᵁ W ≤ ⊤)).op c) = r c :=
    Scheme.presheaf_map_map_apply _ _ _
  have hu' : u = Y.presheaf.map (homOfLE hD).op (p.app W ρ') -
      r c * Y.presheaf.map (homOfLE hD).op (p.app W ρ₀) := by
    simp only [u, map_sub, _root_.map_mul, hc]
  convert key using 1
  rw [map_sub, Modules.map_smul, Modules.map_smul, Modules.map_smul, IsUnit.unit_spec, hu']
  change r g • P.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op (pullbackTop p s') -
    r c • r g • P.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op (pullbackTop p s₀) = _
  rw [show P.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op (pullbackTop p s') = _ from e',
    show P.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op (pullbackTop p s₀) = _ from e₀,
    smul_smul, smul_smul, smul_smul, ← sub_smul]
  congr 1
  ring
/-- Multiplication by a global section on global sections of tensor powers. -/
def mulLin {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {L : X.Modules}
    (s : Γ(L, ⊤)) (m : ℕ) : (L.tensorPow m).H 0 →ₗ[k] (L.tensorPow (m + 1)).H 0 :=
  H.mapLinearMap k (sectionMulPow (homOfGlobalSection L s) m) 0

/-- The line of linear forms vanishing at a point `c` of projective space spans all products
with the remaining coordinate, after extension of scalars, provided these linear forms have
no common zero on the abelian variety. -/
theorem exists_relation_of_cover {k : Type u} [Field k] [CharP k 3]
    (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A] (L : A.left.Modules)
    (hL : IsAmple A.hom L) (hsymm : Nonempty (overPullback ι[A] L ≅ L))
    {n : Type*} [Fintype n] (s : n → Γ(L, ⊤)) (W : n → A.left.Opens)
    (hframe : ∀ l, IsFreeGenerator (L.presheaf.map (homOfLE (le_top : W l ≤ ⊤)).op (s l)))
    (ρ : ∀ l, n → Γ(A.left, W l))
    (hρ : ∀ l j, L.presheaf.map (homOfLE (le_top : W l ≤ ⊤)).op (s j) =
      ρ l j • L.presheaf.map (homOfLE (le_top : W l ≤ ⊤)).op (s l))
    (K : Type u) [Field K] [Algebra k K] (c : n → K) (i₀ : n)
    (hcover : ∀ x : (pullback A.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}),
      ∃ l j, x ∈ (pullback A.hom (Spec.map (CommRingCat.ofHom (algebraMap k K)))).basicOpen
        ((pullback.fst A.hom (Spec.map (CommRingCat.ofHom (algebraMap k K)))).app (W l) (ρ l j) -
          (pullback A.hom (Spec.map (CommRingCat.ofHom (algebraMap k K)))).presheaf.map
            (homOfLE le_top).op (baseConst A.hom (c j)) *
          (pullback.fst A.hom (Spec.map (CommRingCat.ofHom (algebraMap k K)))).app (W l) (ρ l i₀)))
    (d m : ℕ) (hd : topologicalKrullDim A.left ≤ d) (hm : d < m) :
    letI : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
    ∀ z : K ⊗[k] (L.tensorPow m).H 0, ∃ z' : n → K ⊗[k] (L.tensorPow m).H 0,
      (mulLin (k := k) (s i₀) m).baseChange K z =
        ∑ j, ((mulLin (k := k) (s j) m).baseChange K (z' j) -
          c j • (mulLin (k := k) (s i₀) m).baseChange K (z' j)) := by
  let : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  have : QuasiCompact (A.left ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact A.hom)
  have : QuasiSeparated (A.left ↘ Spec (.of k)) := inferInstanceAs (QuasiSeparated A.hom)
  have : L.IsInvertible := hL.isInvertible
  let β := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let B := TateGraph.geometricConstantBaseChange (K := K) A
  let p := pullback.fst A.hom β
  let Y := pullback A.hom β
  let P := (Scheme.Modules.pullback p).obj L
  have hB : IsAbelianVariety B := by
    have : IsIntegral B.left := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian B.hom
    have : IsProper B.hom := inferInstanceAs (IsProper (pullback.snd A.hom β))
    have : Smooth B.hom := inferInstanceAs (Smooth (pullback.snd A.hom β))
    exact IsAbelianVariety.mk
  have : CharP K 3 := charP_of_injective_algebraMap (algebraMap k K).injective 3
  have hP : IsAmple B.hom P := hL.pullback_of_field K
  have hsymmP : Nonempty (overPullback ι[B] P ≅ P) :=
    TateGraph.nonempty_iso_inv_geometricBaseChange A L hsymm
  have hdB : topologicalKrullDim B.left ≤ d :=
    (topologicalKrullDim_fieldExtension (K := K) A.hom).le.trans hd
  obtain ⟨g, hg⟩ := exists_unit_pullbackUnitHom p
  obtain ⟨Φ, Ψ, hΦ, hΨ, hsmul, hcomm⟩ := exists_sectionMulPow_baseChange (k := k) K L m
  let γ (j : n) : Γ(Y, ⊤) := baseConst A.hom (c j)
  let v (j : n) : Γ(P, ⊤) := (g : Γ(Y, ⊤)) • pullbackTop p (s j)
  let t (j : n) : 𝟙_ B.left.Modules ⟶ P := homOfGlobalSection P (v j - γ j • v i₀)
  let f (l j : n) : Γ(Y, p ⁻¹ᵁ W l) := p.app (W l) (ρ l j) -
    Y.presheaf.map (homOfLE (le_top : p ⁻¹ᵁ W l ≤ ⊤)).op (γ j) * p.app (W l) (ρ l i₀)
  let D (a : n × n) : B.left.Opens := Y.basicOpen (f a.1 a.2)
  let e := Fintype.equivFin (n × n)
  have hcov : ⨆ a, D (e.symm a) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨l, j, h⟩ := hcover x
    exact Opens.mem_iSup.mpr ⟨e (l, j), by rw [Equiv.symm_apply_apply]; exact h⟩
  have hfr (a : n × n) : IsFreeGenerator ((t a.2).app (D a) (unitSectionsEquiv (D a) 1)) := by
    have h := isFreeGenerator_sub_smul p (s a.1) (s a.2) (s i₀) (W a.1) (hframe a.1) (ρ a.1 a.2)
      (ρ a.1 i₀) (hρ a.1 a.2) (hρ a.1 i₀) g (γ a.2) (D a) (Y.basicOpen_le _)
      (RingedSpace.isUnit_res_basicOpen _ _)
    exact (homOfGlobalSection_app_one P (v a.2 - γ a.2 • v i₀) (D a)).symm ▸ h
  let T (j : n) := (mulLin (k := k) (s j) m).baseChange K
  let F : (n → K ⊗[k] (L.tensorPow m).H 0) →ₗ[K] K ⊗[k] (L.tensorPow (m + 1)).H 0 :=
    ∑ j, (T j - c j • T i₀) ∘ₗ LinearMap.proj j
  let Q : AddSubgroup ((P.tensorPow (m + 1)).H 0) := (LinearMap.range (Ψ ∘ₗ F)).toAddSubgroup
  have hQ : Q = ⊤ := by
    apply eq_top_of_sectionMul_char_three B P hP hsymmP (fun a => t (e.symm a).2)
      (fun a => D (e.symm a)) hcov (fun a => hfr (e.symm a)) d m hdB hm
    intro a x
    obtain ⟨z, rfl⟩ := hΦ.2 x
    set j := (e.symm a).2
    let τ (j : n) := pullbackUnitHom p (homOfGlobalSection L (s j))
    have h1 := H_map_sectionMulPow_sub_smul (t j) (τ j) (τ i₀) (γ j) (by
      have h1 := homOfGlobalSection_app_one P (v j - γ j • v i₀) ⊤
      rw [Modules.presheaf_map_id_apply] at h1
      refine h1.trans ?_
      rw [show (τ j).app ⊤ (unitSectionsEquiv ⊤ 1) = v j from hg L (s j),
        show (τ i₀).app ⊤ (unitSectionsEquiv ⊤ 1) = v i₀ from hg L (s i₀)]) m (Φ z)
    have h2 : H.map (sectionMulPow (τ j) m) 0 (Φ z) = Ψ (T j z) := hcomm _ z
    have h3 : H.map (sectionMulPow (τ i₀) m) 0 (Φ z) = Ψ (T i₀ z) := hcomm _ z
    classical
    refine ⟨Pi.single j z, ?_⟩
    have hF : F (Pi.single j z) = T j z - c j • T i₀ z := by
      simp only [F, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
      rw [Finset.sum_eq_single j]
      · rw [Pi.single_eq_same]; rfl
      · intro b _ hb
        rw [Pi.single_eq_of_ne hb, map_zero]
      · intro h
        exact absurd (Finset.mem_univ j) h
    change Ψ (F (Pi.single j z)) = H.map (sectionMulPow (t j) m) 0 (Φ z)
    rw [hF, h1, h2, h3, map_sub, _root_.map_smul, hsmul]
    rfl
  intro z
  have hz : Ψ (T i₀ z) ∈ Q := by rw [hQ]; trivial
  obtain ⟨z', hz'⟩ := hz
  refine ⟨z', ?_⟩
  have h : F z' = T i₀ z := hΨ.1 hz'
  refine h.symm.trans ?_
  simp only [F, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rfl

end

end Fpt.MilneConstant
