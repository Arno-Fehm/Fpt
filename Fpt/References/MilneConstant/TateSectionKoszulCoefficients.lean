import Fpt.References.MilneConstant.TateSectionKoszulAcyclic
import WeilConjectures.AlgebraicGeometry.Modules.ClearDenominators

/-! Local coefficient formula for the final Koszul section maps. -/

namespace Fpt.MilneConstant

open CategoryTheory AlgebraicGeometry MonoidalCategory Scheme Scheme.Modules

universe u

noncomputable section

variable {X : Scheme.{u}} {L V : X.Modules}

/-- Cancel the last tensor factor against the first. -/
def cancelSectionTensor (e : L ⊗ V ≅ 𝟙_ X.Modules) (M : X.Modules) :
    (L ⊗ M) ⊗ V ≅ M :=
  (α_ L M V) ≪≫ whiskerLeftIso L (β_ M V) ≪≫ (α_ L V M).symm ≪≫
    whiskerRightIso e M ≪≫ (λ_ M)

private theorem cancelSectionTensor_hom_app (e : L ⊗ V ≅ 𝟙_ X.Modules) {M : X.Modules}
    (U : X.Opens) (l : Γ(L, U)) (x : Γ(M, U)) (v : Γ(V, U)) :
    (cancelSectionTensor e M).hom.app U (tmulSection (tmulSection l x) v) =
      (unitSectionsEquiv U).symm (e.hom.app U (tmulSection l v)) • x := by
  simp only [cancelSectionTensor, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    associator_hom_app_tmulSection, whiskerLeft_app_tmulSection, braiding_hom_app_tmulSection,
    associator_inv_app_tmulSection, whiskerRight_app_tmulSection, leftUnitor_hom_app_tmulSection']

set_option backward.isDefEq.respectTransparency false in
/-- If the local section `s` is `c` times the chosen frame, its Koszul contraction
multiplies the normalized lower-power coefficient by `c`. -/
theorem sectionContraction_coeff (e : L ⊗ V ≅ 𝟙_ X.Modules)
    (s s₀ : 𝟙_ X.Modules ⟶ L) (m : ℕ) (U : X.Opens)
    (h₀ : IsFreeGenerator (s₀.app U (unitSectionsEquiv U 1)))
    (y : Γ(L.tensorPow (m + 1) ⊗ V, U)) :
    (isFreeGenerator_tensorPowSectionOne s₀ h₀ (m + 1)).coeff
        (((sectionContraction e s).app (L.tensorPow (m + 1))).app U y) =
      h₀.coeff (s.app U (unitSectionsEquiv U 1)) *
        (isFreeGenerator_tensorPowSectionOne s₀ h₀ m).coeff
          ((cancelSectionTensor e (L.tensorPow m)).hom.app U y) := by
  let l := s₀.app U (unitSectionsEquiv U 1)
  let x := tensorPowSectionOne s₀ m U
  have hx : IsFreeGenerator x := isFreeGenerator_tensorPowSectionOne s₀ h₀ m
  have hlx : IsFreeGenerator (tmulSection l x) := h₀.tmulSection hx
  obtain ⟨v, hv⟩ := (hlx.bijective_tmulSection_left (N := V) le_rfl).2 y
  have hv' : tmulSection (tmulSection l x) v = y := by simpa using hv
  rw [← hv', cancelSectionTensor_hom_app, hx.coeff_smul_self]
  let c := h₀.coeff (s.app U (unitSectionsEquiv U 1))
  have hs : s.app U (unitSectionsEquiv U 1) = c • l := (h₀.coeff_smul _).symm
  have hc : ((sectionContraction e s).app (L.tensorPow (m + 1))).app U
        (tmulSection (tmulSection l x) v) =
      (c * (unitSectionsEquiv U).symm (e.hom.app U (tmulSection l v))) •
        tensorPowSectionOne s₀ (m + 1) U := by
    change ((L.tensorPow (m + 1) ◁ ((λ_ V).inv ≫ (s ▷ V) ≫ e.hom)) ≫
      (ρ_ (L.tensorPow (m + 1))).hom).app U (tmulSection (tmulSection l x) v) = _
    simp only [Modules.Hom.comp_app, ConcreteCategory.comp_apply, whiskerLeft_app_tmulSection,
      leftUnitor_inv_app, whiskerRight_app_tmulSection, rightUnitor_hom_app_tmulSection',
      hs, smul_tmulSection, Modules.Hom.app_smul, LinearEquiv.map_smul,
      tensorPowSectionOne_succ, l, x]
    rfl
  rw [hc, IsFreeGenerator.coeff_smul_self]

end

end Fpt.MilneConstant

