import Fpt.References.MilneConstant.TateKoszulEvaluation
import Fpt.References.MilneConstant.TateSectionKoszulCoefficients

/-! Generation of a tensor power by an arbitrary family of sections without common zeros. -/

namespace Fpt.MilneConstant

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory TopologicalSpace Scheme
open Scheme.Modules HomologicalComplex MonObj

universe u

noncomputable section

variable {X : Scheme.{u}} {L V : X.Modules}

/-- Multiplication by a section of `L`. -/
def sectionMul (s : 𝟙_ X.Modules ⟶ L) (M : X.Modules) : M ⟶ L ⊗ M :=
  (λ_ M).inv ≫ s ▷ M

theorem sectionMul_app (s : 𝟙_ X.Modules ⟶ L) (M : X.Modules) (U : X.Opens) (x : Γ(M, U)) :
    (sectionMul s M).app U x = tmulSection (s.app U (unitSectionsEquiv U 1)) x := by
  rw [sectionMul, Modules.Hom.comp_app, ConcreteCategory.comp_apply, leftUnitor_inv_app,
    whiskerRight_app_tmulSection]

/-- Multiplication by a section of `L` on tensor powers. -/
def sectionMulPow (s : 𝟙_ X.Modules ⟶ L) (m : ℕ) : L.tensorPow m ⟶ L.tensorPow (m + 1) :=
  sectionMul s (L.tensorPow m)

theorem sectionMulPow_app (s : 𝟙_ X.Modules ⟶ L) (m : ℕ) (U : X.Opens)
    (x : Γ(L.tensorPow m, U)) :
    (sectionMulPow s m).app U x = tmulSection (s.app U (unitSectionsEquiv U 1)) x :=
  sectionMul_app s (L.tensorPow m) U x

/-- Local coefficients of a multiplication map on tensor powers. -/
theorem sectionMulPow_app_eq_smul (t s₀ : 𝟙_ X.Modules ⟶ L) (m : ℕ) (U : X.Opens)
    (h₀ : IsFreeGenerator (s₀.app U (unitSectionsEquiv U 1))) (x : Γ(L.tensorPow m, U)) :
    (sectionMulPow t m).app U x =
      (h₀.coeff (t.app U (unitSectionsEquiv U 1)) *
        (isFreeGenerator_tensorPowSectionOne s₀ h₀ m).coeff x) •
        tensorPowSectionOne s₀ (m + 1) U := by
  have hm := isFreeGenerator_tensorPowSectionOne s₀ h₀ m
  rw [sectionMulPow_app]
  conv_lhs => rw [← h₀.coeff_smul (t.app U (unitSectionsEquiv U 1)), ← hm.coeff_smul x]
  rw [smul_tmulSection, tmulSection_smul, smul_smul, tensorPowSectionOne_succ]
  rfl

private def cancelPow (e : L ⊗ V ≅ 𝟙_ X.Modules) (m : ℕ) :
    (tensorRight V).obj (L.tensorPow (m + 1)) ⟶ L.tensorPow m :=
  (cancelSectionTensor e (L.tensorPow m)).hom

private theorem sectionContraction_app_of_frame (e : L ⊗ V ≅ 𝟙_ X.Modules)
    (t s₀ : 𝟙_ X.Modules ⟶ L) (m : ℕ) (U : X.Opens)
    (h₀ : IsFreeGenerator (s₀.app U (unitSectionsEquiv U 1)))
    (y : Γ((tensorRight V).obj (L.tensorPow (m + 1)), U)) :
    ((sectionContraction e t).app (L.tensorPow (m + 1))).app U y =
      (sectionMulPow t m).app U ((cancelPow e m).app U y) := by
  have h := sectionContraction_coeff e t s₀ m U h₀ y
  rw [IsFreeGenerator.coeff_eq_iff] at h
  exact h.symm.trans (sectionMulPow_app_eq_smul t s₀ m U h₀ ((cancelPow e m).app U y)).symm

/-- Contraction by a section is cancellation followed by multiplication by the section. -/
private theorem sectionContraction_app_eq (e : L ⊗ V ≅ 𝟙_ X.Modules) {r : ℕ}
    (s : Fin r → (𝟙_ X.Modules ⟶ L)) (W : Fin r → X.Opens) (hW : ⨆ i, W i = ⊤)
    (hframe : ∀ i, IsFreeGenerator ((s i).app (W i) (unitSectionsEquiv (W i) 1)))
    (t : 𝟙_ X.Modules ⟶ L) (m : ℕ) (y : Γ((tensorRight V).obj (L.tensorPow (m + 1)), ⊤)) :
    ((sectionContraction e t).app (L.tensorPow (m + 1))).app ⊤ y =
      (sectionMulPow t m).app ⊤ ((cancelPow e m).app ⊤ y) := by
  apply TopCat.Sheaf.eq_of_locally_eq' ⟨(L.tensorPow (m + 1)).presheaf,
    (L.tensorPow (m + 1)).isSheaf⟩ W ⊤ (fun i => homOfLE le_top) (by rw [hW])
  intro i
  have h₁ := Hom.app_presheaf_map ((sectionContraction e t).app (L.tensorPow (m + 1)))
    (homOfLE (le_top : W i ≤ ⊤)) y
  have h₂ := Hom.app_presheaf_map (sectionMulPow t m)
    (homOfLE (le_top : W i ≤ ⊤)) ((cancelPow e m).app ⊤ y)
  have h₃ := Hom.app_presheaf_map (cancelPow e m) (homOfLE (le_top : W i ≤ ⊤)) y
  refine h₁.symm.trans (Eq.trans ?_ h₂)
  rw [← h₃]
  exact sectionContraction_app_of_frame e t (s i) m (W i) (hframe i) _

private theorem H_sectionContraction_eq (e : L ⊗ V ≅ 𝟙_ X.Modules) {r : ℕ}
    (s : Fin r → (𝟙_ X.Modules ⟶ L)) (W : Fin r → X.Opens) (hW : ⨆ i, W i = ⊤)
    (hframe : ∀ i, IsFreeGenerator ((s i).app (W i) (unitSectionsEquiv (W i) 1)))
    (t : 𝟙_ X.Modules ⟶ L) (m : ℕ) (x : ((tensorRight V).obj (L.tensorPow (m + 1))).H 0) :
    H.map ((sectionContraction e t).app (L.tensorPow (m + 1))) 0 x =
      H.map (sectionMulPow t m) 0 (H.map (cancelPow e m) 0 x) := by
  apply (H.zeroLinearEquiv (L.tensorPow (m + 1))).injective
  have h₁ := H.zeroLinearEquiv_map ((sectionContraction e t).app (L.tensorPow (m + 1))) x
  have h₂ := H.zeroLinearEquiv_map (sectionMulPow t m) (H.map (cancelPow e m) 0 x)
  have h₃ := H.zeroLinearEquiv_map (cancelPow e m) x
  have h₄ := sectionContraction_app_eq e s W hW hframe t m (H.zeroLinearEquiv _ x)
  rw [← h₃] at h₄
  exact h₁.trans (h₄.trans h₂.symm)

/-- Above the dimension, the products with an arbitrary family of sections without
common zeros span the sections of the next power of a symmetric ample line bundle. -/
theorem eq_top_of_sectionMul_char_three {k : Type u} [Field k] [CharP k 3]
    (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    (L : A.left.Modules) (hL : IsAmple A.hom L)
    (hsymm : Nonempty (overPullback ι[A] L ≅ L))
    {r : ℕ} (s : Fin r → (𝟙_ A.left.Modules ⟶ L)) (W : Fin r → A.left.Opens)
    (hW : ⨆ i, W i = ⊤)
    (hframe : ∀ i, IsFreeGenerator ((s i).app (W i) (unitSectionsEquiv (W i) 1)))
    (d m : ℕ) (hd : topologicalKrullDim A.left ≤ d) (hm : d < m)
    (Q : AddSubgroup ((L.tensorPow (m + 1)).H 0))
    (hQ : ∀ i (x : (L.tensorPow m).H 0), H.map (sectionMulPow (s i) m) 0 x ∈ Q) :
    Q = ⊤ := by
  have : L.IsInvertible := hL.isInvertible
  obtain ⟨e⟩ : Nonempty (L ⊗ Lᵛ ≅ 𝟙_ A.left.Modules) := by
    exact nonempty_tensorObj_dual_iso_unit L
  let S := List.ofFn fun i => sectionContraction e (s i)
  let N := L.tensorPow (m + 1)
  let M := (single A.left.Modules (.up ℤ) 0).obj N
  let K := koszulCones (tensorRight Lᵛ) S M
  have hsurj : Function.Surjective (H.map (K.d (-1) 0) 0) := by
    let : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
    have : IsProper (A.left ↘ Spec (.of k)) := inferInstanceAs (IsProper A.hom)
    have : IsNoetherian A.left := isNoetherian_of_isProper k
    have hK : K.Acyclic := acyclic_sectionKoszulCones e s W hW hframe M
    have hpos : IsZero (K.X 1) := isZero_pos_koszulCones (tensorRight Lᵛ) S M
      (fun i hi => isZero_single_obj_X (.up ℤ) 0 _ i (by omega)) 1 (by decide)
    apply surjective_H_zero_d_of_acyclic d hd K hK hpos
    intro i hi hid
    have h := subsingleton_H_koszulCones_symmetric_ample_terms A L Lᵛ hL hsymm e S
      (m + 1) (i + 1) i (by omega) hi
    rw [show -(i : ℤ) - 1 = -((i + 1 : ℕ) : ℤ) by omega]
    exact h
  refine eq_top_of_koszul_d_surjective (tensorRight Lᵛ) S N Q (fun a ha x => ?_) hsurj
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  have key : H.map ((sectionContraction e (s i)).app N) 0 x =
      H.map (sectionMulPow (s i) m) 0 (H.map (cancelPow e m) 0 x) :=
    H_sectionContraction_eq e s W hW hframe (s i) m x
  rw [key]
  exact hQ i _

end

end Fpt.MilneConstant
