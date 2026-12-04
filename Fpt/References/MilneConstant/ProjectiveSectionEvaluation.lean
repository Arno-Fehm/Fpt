import Fpt.References.MilneConstant.ProjectiveRelationFunctionals

/-! Evaluation of global sections of a line bundle at a field-valued point. -/

namespace Fpt.MilneConstant

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory TopologicalSpace Scheme
open Scheme.Modules ProjectiveSpace
open scoped TensorProduct

universe u

noncomputable section

section Evaluation

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {L : X.Modules}
  {κ : Type u} [Field κ] [Algebra k κ] (q : Spec (.of κ) ⟶ X)
  (hq : q ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k κ)))
  (U : X.Opens) (hU : ⊤ ≤ q ⁻¹ᵁ U) (σ : 𝟙_ X.Modules ⟶ L)
  (hσ : IsFreeGenerator (σ.app U (unitSectionsEquiv U 1)))

/-- Evaluation of functions at a point. -/
def pointEval : Γ(X, U) →+* κ :=
  (q.appLE U ⊤ hU ≫ (Scheme.ΓSpecIso (.of κ)).hom).hom

include hq in
theorem pointEval_globalSections (c : k) :
    letI : X.Over (Spec (.of k)) := ⟨f⟩
    pointEval q U hU (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (globalSectionsRingHom k c)) =
      algebraMap k κ c := by
  let : X.Over (Spec (.of k)) := ⟨f⟩
  have h1 : X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ q.appLE U ⊤ hU = q.appTop := by
    exact (Scheme.Hom.map_appLE q hU (homOfLE (le_top : U ≤ ⊤)).op).trans
      (Scheme.Hom.appLE_eq_app q)
  have h2 : (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ q.appTop ≫ (Scheme.ΓSpecIso (.of κ)).hom =
      CommRingCat.ofHom (algebraMap k κ) := by
    rw [← Scheme.Hom.comp_appTop_assoc, hq]
    simp
  have h3 := ConcreteCategory.congr_hom h2 c
  have h4 := ConcreteCategory.congr_hom h1 (f.appTop ((Scheme.ΓSpecIso (.of k)).inv c))
  refine Eq.trans ?_ h3
  exact congrArg (Scheme.ΓSpecIso (.of κ)).hom h4

/-- Evaluation of global sections of a tensor power at a point, in terms of a local frame. -/
def sectionEval (m : ℕ) : (L.tensorPow m).H 0 →+ κ where
  toFun x := pointEval q U hU ((isFreeGenerator_tensorPowSectionOne σ hσ m).coeff
    ((L.tensorPow m).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (H.zeroLinearEquiv _ x)))
  map_zero' := by rw [map_zero, map_zero, IsFreeGenerator.coeff_zero, map_zero]
  map_add' x y := by rw [map_add, map_add, IsFreeGenerator.coeff_add, map_add]

theorem sectionEval_smul_function (m : ℕ) (g : Γ(X, ⊤)) (x : (L.tensorPow m).H 0) :
    sectionEval q U hU σ hσ m (g • x) =
      pointEval q U hU (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op g) *
        sectionEval q U hU σ hσ m x := by
  have h : (L.tensorPow m).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
      (H.zeroLinearEquiv (L.tensorPow m) (g • x)) =
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op g •
        (L.tensorPow m).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
          (H.zeroLinearEquiv (L.tensorPow m) x) := by
    rw [LinearEquiv.map_smul, Modules.map_smul]
  have h2 := congrArg (isFreeGenerator_tensorPowSectionOne σ hσ m).coeff h
  rw [IsFreeGenerator.coeff_smul_left] at h2
  exact (congrArg (pointEval q U hU) h2).trans (RingHom.map_mul _ _ _)

include hq in
theorem sectionEval_smul (m : ℕ) (c : k) (x : (L.tensorPow m).H 0) :
    letI : X.Over (Spec (.of k)) := ⟨f⟩
    sectionEval q U hU σ hσ m (c • x) = algebraMap k κ c * sectionEval q U hU σ hσ m x := by
  let : X.Over (Spec (.of k)) := ⟨f⟩
  rw [← pointEval_globalSections f q hq U hU c]
  exact sectionEval_smul_function q U hU σ hσ m (globalSectionsRingHom k c) x

theorem sectionEval_sectionMulPow (t : 𝟙_ X.Modules ⟶ L) (m : ℕ) (x : (L.tensorPow m).H 0) :
    sectionEval q U hU σ hσ (m + 1) (H.map (sectionMulPow t m) 0 x) =
      pointEval q U hU (hσ.coeff (t.app U (unitSectionsEquiv U 1))) *
        sectionEval q U hU σ hσ m x := by
  change pointEval q U hU ((isFreeGenerator_tensorPowSectionOne σ hσ (m + 1)).coeff
    ((L.tensorPow (m + 1)).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
      (H.zeroLinearEquiv _ (H.map (sectionMulPow t m) 0 x)))) = _
  have h := Hom.app_presheaf_map (sectionMulPow t m) (homOfLE (le_top : U ≤ ⊤))
    (H.zeroLinearEquiv _ x)
  rw [H.zeroLinearEquiv_map (sectionMulPow t m) x, ← h,
    sectionMulPow_app_eq_smul t σ m U hσ, IsFreeGenerator.coeff_smul_self, _root_.map_mul]
  rfl

theorem exists_sectionEval_eq_one (m : ℕ) : ∃ x, sectionEval q U hU σ hσ m x = 1 := by
  refine ⟨(H.zeroLinearEquiv _).symm (tensorPowSectionOne σ m ⊤), ?_⟩
  change pointEval q U hU ((isFreeGenerator_tensorPowSectionOne σ hσ m).coeff
    ((L.tensorPow m).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
      (H.zeroLinearEquiv _ ((H.zeroLinearEquiv _).symm (tensorPowSectionOne σ m ⊤))))) = 1
  rw [LinearEquiv.apply_symm_apply, presheaf_map_tensorPowSectionOne]
  have h : (isFreeGenerator_tensorPowSectionOne σ hσ m).coeff (tensorPowSectionOne σ m U) = 1 :=
    ((isFreeGenerator_tensorPowSectionOne σ hσ m).coeff_eq_iff _ _).mpr (one_smul _ _)
  rw [h, map_one]

end Evaluation

end

end Fpt.MilneConstant
