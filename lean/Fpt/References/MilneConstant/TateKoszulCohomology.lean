import WeilConjectures.AlgebraicGeometry.Cohomology.DualityPairing
import WeilConjectures.AlgebraicGeometry.Cohomology.Exact
import WeilConjectures.AlgebraicGeometry.Cohomology.EulerChar
import WeilConjectures.Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! The cohomological range needed from the Koszul resolution of generating sections. -/

namespace Fpt.MilneConstant

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory MonObj Scheme Scheme.Modules

universe u

/-- In a resolution on a scheme of dimension at most `d`, vanishing of the positive diagonal
cohomology of its terms up to degree `d` suffices to lift global sections across the augmentation. -/
theorem surjective_H_zero_of_shortExact_resolution {X : Scheme.{u}} [IsNoetherian X]
    (d : ℕ) (hd : topologicalKrullDim X ≤ d) (K E : ℕ → X.Modules)
    (f : ∀ i, K (i + 1) ⟶ E i) (g : ∀ i, E i ⟶ K i)
    (hzero : ∀ i, f i ≫ g i = 0)
    (hex : ∀ i ≤ d, (ShortComplex.mk (f i) (g i) (hzero i)).ShortExact)
    (hvan : ∀ i : ℕ, 0 < i → i ≤ d → Subsingleton ((E i).H i)) :
    Function.Surjective (H.map (g 0) 0) := by
  have htop : Subsingleton ((K (d + 1)).H (d + 1)) :=
    subsingleton_H_of_topologicalKrullDim_lt _ (hd.trans_lt (by exact_mod_cast d.lt_succ_self))
  have hshift : ∀ i : ℕ, 1 ≤ i → i ≤ d + 1 → Subsingleton ((K i).H i) := by
    intro i hi hid
    refine Nat.decreasingInduction' (P := fun j => Subsingleton ((K j).H j)) ?_ hid htop
    intro j hj hj₀ ht
    have hjd : j ≤ d := Nat.le_of_lt_succ hj
    have : Subsingleton ((K (j + 1)).H (j + 1)) := ht
    have : Subsingleton ((E j).H j) := hvan j (hi.trans hj₀) hjd
    exact (H.surjective_map_g (hex j hjd) j).subsingleton
  have : Subsingleton ((K 1).H 1) := hshift 1 le_rfl (by omega)
  exact H.surjective_map_g (hex 0 (Nat.zero_le _)) 0

private theorem cycles_shortExact_of_acyclic {X : Scheme.{u}} (K : CochainComplex X.Modules ℤ)
    (hK : K.Acyclic) (i j : ℤ) (hij : i + 1 = j) : (K.cyclesShortComplex i j).ShortExact := by
  subst j
  let S := K.cyclesShortComplex i (i + 1)
  let D := ShortComplex.mk (K.iCycles i) (K.d i (i + 1)) (K.iCycles_d i (i + 1))
  have hD : D.Exact := D.exact_of_f_is_kernel (K.cyclesIsKernel i (i + 1) (by simp))
  let a : S ⟶ D :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := K.iCycles (i + 1)
      comm₁₂ := by
        change 𝟙 (K.cycles i) ≫ K.iCycles i = K.iCycles i ≫ 𝟙 (K.X i)
        simp
      comm₂₃ := by
        change 𝟙 (K.X i) ≫ K.d i (i + 1) = K.toCycles i (i + 1) ≫ K.iCycles (i + 1)
        simp }
  have : Epi a.τ₁ := by change Epi (𝟙 (K.cycles i)); infer_instance
  have : IsIso a.τ₂ := by change IsIso (𝟙 (K.X i)); infer_instance
  have : Mono a.τ₃ := by change Mono (K.iCycles (i + 1)); infer_instance
  have : Mono S.f := by change Mono (K.iCycles i); infer_instance
  have : Epi (S.g) := (hK (i + 1)).epi_toCycles i (by simp)
  have hS : S.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono a).mpr hD
  exact { exact := hS, mono_f := ‹Mono S.f›, epi_g := ‹Epi S.g› }

/-- Cohomology of the degree `-1` term surjects onto global sections of the degree-zero cycles
of an acyclic complex once the relevant finitely many terms have diagonal vanishing. -/
theorem surjective_H_zero_toCycles_of_acyclic {X : Scheme.{u}} [IsNoetherian X]
    (d : ℕ) (hd : topologicalKrullDim X ≤ d) (K : CochainComplex X.Modules ℤ) (hK : K.Acyclic)
    (hterms : ∀ i : ℕ, 0 < i → i ≤ d → Subsingleton ((K.X (-(i : ℤ) - 1)).H i)) :
    Function.Surjective (H.map (K.toCycles (-1) 0) 0) := by
  let F (i : ℕ) := K.cycles (-(i : ℤ))
  let E (i : ℕ) := K.X (-((i + 1 : ℕ) : ℤ))
  let f (i : ℕ) : F (i + 1) ⟶ E i := K.iCycles _
  let g (i : ℕ) : E i ⟶ F i := K.toCycles _ _
  have hz (i : ℕ) : f i ≫ g i = 0 := (K.cyclesShortComplex _ _).zero
  have hex (i : ℕ) (_ : i ≤ d) : (ShortComplex.mk (f i) (g i) (hz i)).ShortExact :=
    cycles_shortExact_of_acyclic K hK _ _ (by push_cast; ring)
  have hvan (i : ℕ) (hi : 0 < i) (hi' : i ≤ d) : Subsingleton ((E i).H i) := by
    change Subsingleton ((K.X (-((i + 1 : ℕ) : ℤ))).H i)
    rw [show -((i + 1 : ℕ) : ℤ) = -(i : ℤ) - 1 by omega]
    exact hterms i hi hi'
  exact surjective_H_zero_of_shortExact_resolution d hd F E f g hz hex hvan

/-- When the degree-one term vanishes, the last differential itself is surjective on `H⁰`
under the finite range of diagonal vanishing. -/
theorem surjective_H_zero_d_of_acyclic {X : Scheme.{u}} [IsNoetherian X]
    (d : ℕ) (hd : topologicalKrullDim X ≤ d) (K : CochainComplex X.Modules ℤ)
    (hK : K.Acyclic) (hpos : IsZero (K.X 1))
    (hvan : ∀ i : ℕ, 0 < i → i ≤ d → Subsingleton ((K.X (-(i : ℤ) - 1)).H i)) :
    Function.Surjective (H.map (K.d (-1) 0) 0) := by
  have hsurj := surjective_H_zero_toCycles_of_acyclic d hd K hK hvan
  have : IsIso (K.iCycles 0) := K.isIso_iCycles 0 1 (by simp) (hpos.eq_of_tgt _ _)
  intro x
  obtain ⟨y, hy⟩ := hsurj (H.map (inv (K.iCycles 0)) 0 x)
  exact ⟨y, by rw [← K.toCycles_i (-1) 0, H.map_comp_apply, hy, ← H.map_comp_apply,
    IsIso.inv_hom_id, H.map_id_apply]⟩

end Fpt.MilneConstant
