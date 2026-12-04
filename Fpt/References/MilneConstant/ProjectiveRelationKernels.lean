import Fpt.References.MilneConstant.ProjectiveSectionEvaluation

/-! Equal relation kernels give equal images of two projective embeddings. -/

namespace Fpt.MilneConstant

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory TopologicalSpace Scheme
open Scheme.Modules ProjectiveSpace MonObj
open scoped TensorProduct

universe u

noncomputable section

variable {k : Type u} [Field k] {n : Type u}

/-- The pullback of a homogeneous coordinate. -/
def coordinateForm {X : Scheme.{u}} (i : X ⟶ ℙ(n; Spec (.of k))) (j : n) :
    Γ(twistRestrict i 1, ⊤) :=
  pullbackTop i (twistOneSection n (Spec (.of k)) j)

/-- The linear relations with coefficients in the sections of a power of `𝒪(1)`, in terms
of given generators of these sections. -/
def formKernel [Fintype n] (A : Over (Spec (.of k))) (i : A.left ⟶ ℙ(n; Spec (.of k))) (m a : ℕ) :
    letI : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
    ((Fin a → k) →ₗ[k] ((twistRestrict i 1).tensorPow m).H 0) → Submodule k (n → Fin a → k) :=
  letI : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  fun w => LinearMap.ker (∑ j, mulLin (k := k) (coordinateForm i j) m ∘ₗ w ∘ₗ LinearMap.proj j)

theorem mem_formKernel [Fintype n] (A : Over (Spec (.of k))) (i : A.left ⟶ ℙ(n; Spec (.of k)))
    (m a : ℕ) :
    letI : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
    ∀ (w : (Fin a → k) →ₗ[k] ((twistRestrict i 1).tensorPow m).H 0) (v : n → Fin a → k),
      v ∈ formKernel A i m a w ↔ ∑ j, mulLin (k := k) (coordinateForm i j) m (w (v j)) = 0 := by
  intro w v
  simp only [formKernel, LinearMap.mem_ker, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]

theorem isFreeGenerator_coordinateForm {X : Scheme.{u}} (i : X ⟶ ℙ(n; Spec (.of k))) (l : n) :
    IsFreeGenerator ((twistRestrict i 1).presheaf.map
      (homOfLE (le_top : i ⁻¹ᵁ standardOpen n (Spec (.of k)) l ≤ ⊤)).op (coordinateForm i l)) :=
  isFreeGenerator_pullbackSection_twistOneSection i l

theorem coordinateForm_map_eq_smul {X : Scheme.{u}} (i : X ⟶ ℙ(n; Spec (.of k))) (l j : n) :
    (twistRestrict i 1).presheaf.map
        (homOfLE (le_top : i ⁻¹ᵁ standardOpen n (Spec (.of k)) l ≤ ⊤)).op (coordinateForm i j) =
      i.app _ (coordRatio n (Spec (.of k)) l j) • (twistRestrict i 1).presheaf.map
        (homOfLE (le_top : i ⁻¹ᵁ standardOpen n (Spec (.of k)) l ≤ ⊤)).op (coordinateForm i l) :=
  pullbackSection_twistOneSection_map_eq_smul i j l

/-- Relations among the forms on the first variety vanish at its points. -/
theorem sum_eq_zero_of_mem_formKernel [Fintype n] (A : Over (Spec (.of k)))
    (i : A.left ⟶ ℙ(n; Spec (.of k))) (m a : ℕ)
    {κ : Type u} [Field κ] [Algebra k κ] (q : Spec (.of κ) ⟶ A.left)
    (hq : q ≫ A.hom = Spec.map (CommRingCat.ofHom (algebraMap k κ)))
    (i₀ : n) (hU : ⊤ ≤ q ⁻¹ᵁ (i ⁻¹ᵁ standardOpen n (Spec (.of k)) i₀)) :
    letI : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
    ∀ (w : (Fin a → k) →ₗ[k] ((twistRestrict i 1).tensorPow m).H 0),
      Function.Surjective w → ∃ u : Fin a → κ, (∃ l, u l ≠ 0) ∧
        ∀ v ∈ formKernel A i m a w, ∑ j, ∑ l, v j l •
          (pointEval q _ hU (i.app _ (coordRatio n (Spec (.of k)) i₀ j)) * u l) = 0 := by
  let : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  intro w hw
  classical
  let U := i ⁻¹ᵁ standardOpen n (Spec (.of k)) i₀
  let L := twistRestrict i 1
  let σ (j : n) : 𝟙_ A.left.Modules ⟶ L := homOfGlobalSection L (coordinateForm i j)
  have hσv (j : n) : (σ j).app U (unitSectionsEquiv U 1) =
      L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (coordinateForm i j) :=
    homOfGlobalSection_app_one L (coordinateForm i j) U
  have hσ : IsFreeGenerator ((σ i₀).app U (unitSectionsEquiv U 1)) := by
    rw [hσv]; exact isFreeGenerator_coordinateForm i i₀
  let ψ (r : ℕ) : (L.tensorPow r).H 0 →ₗ[k] κ :=
    { sectionEval q U hU (σ i₀) hσ r with
      map_smul' := fun c x => (sectionEval_smul A.hom q hq U hU (σ i₀) hσ r c x).trans
        (Algebra.smul_def c _).symm }
  have hψ (j : n) (x : (L.tensorPow m).H 0) : ψ (m + 1) (mulLin (k := k) (coordinateForm i j) m x) =
      pointEval q U hU (i.app _ (coordRatio n (Spec (.of k)) i₀ j)) * ψ m x := by
    refine (sectionEval_sectionMulPow q U hU (σ i₀) hσ (σ j) m x).trans ?_
    have hc : hσ.coeff ((σ j).app U (unitSectionsEquiv U 1)) =
        i.app _ (coordRatio n (Spec (.of k)) i₀ j) := by
      rw [IsFreeGenerator.coeff_eq_iff, hσv, hσv]
      exact (coordinateForm_map_eq_smul i i₀ j).symm
    rw [hc]
    rfl
  let u (l : Fin a) : κ := ψ m (w (fun j => if l = j then 1 else 0))
  have hwu (y : Fin a → k) : ψ m (w y) = ∑ l, y l • u l :=
    LinearMap.pi_apply_eq_sum_univ (ψ m ∘ₗ w) y
  refine ⟨u, ?_, fun v hv => ?_⟩
  · by_contra h
    push Not at h
    obtain ⟨x, hx⟩ := exists_sectionEval_eq_one q U hU (σ i₀) hσ m
    obtain ⟨y, rfl⟩ := hw x
    have h1 : ψ m (w y) = 1 := hx
    rw [hwu] at h1
    simp only [h, smul_zero, Finset.sum_const_zero] at h1
    exact zero_ne_one h1
  · rw [mem_formKernel] at hv
    have h1 := congrArg (ψ (m + 1)) hv
    rw [map_sum, map_zero] at h1
    simp only [hψ, hwu, Finset.mul_sum, mul_smul_comm] at h1
    exact h1

/-- Two embedded abelian varieties with the same relations have comparable images. -/
theorem range_subset_of_formKernel_eq [CharP k 3] [Fintype n]
    (A B : Over (Spec (.of k))) [GrpObj B] [IsAbelianVariety B]
    (i : A.left ⟶ ℙ(n; Spec (.of k))) (i' : B.left ⟶ ℙ(n; Spec (.of k)))
    (hi : i ≫ ℙ(n; Spec (.of k)) ↘ Spec (.of k) = A.hom)
    (hi' : i' ≫ ℙ(n; Spec (.of k)) ↘ Spec (.of k) = B.hom)
    (hL : IsAmple B.hom (twistRestrict i' 1))
    (hsymm : Nonempty (overPullback ι[B] (twistRestrict i' 1) ≅ twistRestrict i' 1))
    (d m a : ℕ) (hd : topologicalKrullDim B.left ≤ d) (hm : d < m) :
    letI : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
    letI : B.left.Over (Spec (.of k)) := ⟨B.hom⟩
    ∀ (w : (Fin a → k) →ₗ[k] ((twistRestrict i 1).tensorPow m).H 0)
      (w' : (Fin a → k) →ₗ[k] ((twistRestrict i' 1).tensorPow m).H 0),
      Function.Surjective w → Function.Surjective w' →
      formKernel B i' m a w' ≤ formKernel A i m a w → Set.range i ⊆ Set.range i' := by
  let : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  let : B.left.Over (Spec (.of k)) := ⟨B.hom⟩
  intro w w' hw hw' hker
  rintro _ ⟨y, rfl⟩
  by_contra hne
  let κ : Type u := A.left.residueField y
  let : Field κ := inferInstanceAs (Field (A.left.residueField y))
  let q : Spec (.of κ) ⟶ A.left := A.left.fromSpecResidueField y
  let : Algebra k κ := (Spec.preimage (R := .of k) (S := .of κ) (q ≫ A.hom)).hom.toAlgebra
  have hq : q ≫ A.hom = Spec.map (CommRingCat.ofHom (algebraMap k κ)) := by
    exact (Spec.map_preimage (q ≫ A.hom)).symm
  obtain ⟨i₀, hi₀⟩ : ∃ l, i y ∈ standardOpen n (Spec (.of k)) l := by
    have : i y ∈ ⨆ l, standardOpen n (Spec (.of k)) l := by
      rw [iSup_standardOpen]; trivial
    exact Opens.mem_iSup.mp this
  have hqy (t : Spec (.of κ)) : q t = y := Scheme.fromSpecResidueField_apply _ _
  have hU : ⊤ ≤ q ⁻¹ᵁ (i ⁻¹ᵁ standardOpen n (Spec (.of k)) i₀) := by
    intro t _
    change i (q t) ∈ standardOpen n (Spec (.of k)) i₀
    exact (congrArg (fun t => i t) (hqy t)).symm ▸ hi₀
  obtain ⟨u, ⟨l, hl⟩, hu⟩ := sum_eq_zero_of_mem_formKernel A i m a q hq i₀ hU w hw
  let c (j : n) : κ := pointEval q _ hU (i.app _ (coordRatio n (Spec (.of k)) i₀ j))
  have hc₀ : c i₀ = 1 := by
    simp only [c, coordRatio_self, map_one]
  apply hl
  refine functional_eq_zero_of_relation w' hw'
    (fun j => mulLin (k := k) (coordinateForm i' j) m) c i₀ hc₀ u
    (fun v hv => hu v (hker ((mem_formKernel B i' m a w' v).mpr hv))) ?_ l
  refine exists_relation_of_cover B (twistRestrict i' 1) hL hsymm (coordinateForm i')
    (fun l => i' ⁻¹ᵁ standardOpen n (Spec (.of k)) l) (isFreeGenerator_coordinateForm i')
    (fun l j => i'.app _ (coordRatio n (Spec (.of k)) l j)) (coordinateForm_map_eq_smul i')
    κ c i₀ ?_ d m hd hm
  refine exists_mem_basicOpen_of_notMem B.hom i' hi' (q ≫ i) ?_ i₀ hU ?_ c ?_
  · rw [Category.assoc, hi, hq]
  · exact (congrArg (fun t => i t) (hqy _)).symm ▸ hne
  · intro j
    have h1 : (Scheme.ΓSpecIso (.of κ)).inv (c j) =
        q.appLE _ ⊤ hU (i.app _ (coordRatio n (Spec (.of k)) i₀ j)) :=
      (Scheme.ΓSpecIso (.of κ)).hom_inv_id_apply _
    rw [h1]
    exact (ConcreteCategory.congr_hom (Scheme.Hom.comp_appLE q i (standardOpen n (Spec (.of k)) i₀) ⊤ hU)
      (coordRatio n (Spec (.of k)) i₀ j)).symm

end

end Fpt.MilneConstant
