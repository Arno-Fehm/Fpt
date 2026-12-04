import Fpt.References.MilneConstant.ThetaGaloisInvariantTensor
import Fpt.References.MilneConstant.ThetaGlobalSectionsBaseChange
import Fpt.References.MilneConstant.TateThetaGaloisModel
import WeilConjectures.AlgebraicGeometry.Modules.PresentationSections

/-! Descent of invariant global sections over an arbitrary Galois extension. -/

namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules
open scoped AlgebraicGeometry.Scheme.Modules TensorProduct

universe u
noncomputable section
set_option quotPrecheck false

variable {k K : Type u} [Field k] [Field K] [Algebra k K] (A : Over (Spec (.of k)))

local notation "p" => baseChangeFst (S := K) A.hom
local notation "q" => baseChangeSnd (S := K) A.hom
local notation "Lₖ[" L "]" => baseChangedModule (S := K) A.hom L
local notation "Γₖ[" L "]" => globalSectionsOver q Lₖ[L]
local notation "Γ₀[" L "]" => globalSectionsOver A.hom L

private def sectionTransport {X : Scheme.{u}} (f : X ⟶ X) (r : X ⟶ Spec (.of K))
    {L : X.Modules} (e : (Scheme.Modules.pullback f).obj L ≅ L) :
    globalSectionsOver r L →+ globalSectionsOver r L :=
  (e.hom.app ⊤).hom.comp (pullbackΓ f L).hom

/-- Semilinear transport on the global sections of the pullback of a
ground-field module. -/
def galoisGlobalSectionMap (L : A.left.Modules) (σ : K ≃ₐ[k] K) : Γₖ[L] →+ Γₖ[L] :=
  sectionTransport (geometricGaloisSchemeMap A σ) q (geometricGaloisSchemeMap_lineBundleIso A σ L)

private theorem sectionTransport_scalar {X : Scheme.{u}} (f : X ⟶ X) (r : X ⟶ Spec (.of K))
    (σ : K ≃ₐ[k] K) (w : f ≫ r = r ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)) (c : K) :
    f.appTop (((Scheme.ΓSpecIso (.of K)).inv ≫ r.appTop).hom c) =
        ((Scheme.ΓSpecIso (.of K)).inv ≫ r.appTop).hom (σ c) := by
  change ((Scheme.ΓSpecIso (.of K)).inv ≫ r.appTop ≫ f.appTop) c = _
  rw [← Scheme.Hom.comp_appTop, w, Scheme.Hom.comp_appTop,
    ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  rfl

private theorem sectionTransport_smul {X : Scheme.{u}} (f : X ⟶ X) (r : X ⟶ Spec (.of K))
    (σ : K ≃ₐ[k] K) (w : f ≫ r = r ≫ Spec.map (CommRingCat.ofHom σ.toRingHom))
    {L : X.Modules} (e : (Scheme.Modules.pullback f).obj L ≅ L)
    (c : K) (s : globalSectionsOver r L) :
    sectionTransport f r e (c • s) = σ c • sectionTransport f r e s := by
  let t : Γ(L, ⊤) := s
  change e.hom.app ⊤ (pullbackΓ f L (((Scheme.ΓSpecIso (.of K)).inv ≫ r.appTop).hom c • t)) =
    ((Scheme.ΓSpecIso (.of K)).inv ≫ r.appTop).hom (σ c) • e.hom.app ⊤ (pullbackΓ f L t)
  rw [pullbackΓ_smul_appTop, sectionTransport_scalar f r σ w]
  exact e.hom.app_smul _ _

/-- The Galois map acts by the automorphism on coefficients. -/
theorem galoisGlobalSectionMap_smul (L : A.left.Modules) (σ : K ≃ₐ[k] K)
    (c : K) (s : Γₖ[L]) :
    galoisGlobalSectionMap A L σ (c • s) = σ c • galoisGlobalSectionMap A L σ s :=
  sectionTransport_smul (geometricGaloisSchemeMap A σ) q σ
    (geometricGaloisSchemeMap_snd A σ) (geometricGaloisSchemeMap_lineBundleIso A σ L) c s

/-- The semilinear action fixes the pullback of each ground-field section. -/
theorem galoisGlobalSectionMap_pullback (L : A.left.Modules) (σ : K ≃ₐ[k] K)
    (s : Γ₀[L]) :
    galoisGlobalSectionMap A L σ (pullbackΓ p L s) = pullbackΓ p L s :=
  pullbackCompOfEq_hom_app_pullbackΓ (geometricGaloisSchemeMap A σ) p p
    (geometricGaloisSchemeMap_fst A σ) L s

set_option maxHeartbeats 1000000 in
/-- Every invariant global section is the pullback of a unique section of
the ground module. The Galois field need not be a finite extension. -/
theorem existsUnique_globalSection_of_galoisInvariant
    [IsGalois k K] [CompactSpace A.left] [IsSeparated A.hom]
    (L : A.left.Modules) [L.IsQuasicoherent] (s : Γₖ[L])
    (hs : ∀ σ : K ≃ₐ[k] K, galoisGlobalSectionMap A L σ s = s) :
    ∃! t : Γ₀[L], pullbackΓ p L t = s := by
  obtain ⟨e, he⟩ := exists_field_globalSections_baseChange (K := K) A.hom L
  have hp (t : Γ₀[L]) : e (1 ⊗ₜ[k] t) = pullbackΓ p L t :=
    (he t).trans (pullbackΓ_apply p L t).symm
  have equivariant (σ : K ≃ₐ[k] K) (z : K ⊗[k] Γ₀[L]) :
      e (TensorProduct.map σ.toAlgHom.toLinearMap (LinearMap.id : Γ₀[L] →ₗ[k] Γ₀[L]) z) =
        galoisGlobalSectionMap A L σ (e z) := by
    induction z using TensorProduct.inductionOn with
    | tmul c t =>
        rw [TensorProduct.map_tmul]
        change e ((σ c) ⊗ₜ[k] t) = _
        have scalar (a : K) : a ⊗ₜ[k] t = a • ((1 : K) ⊗ₜ[k] t) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [scalar (σ c), scalar c]
        have fixed : galoisGlobalSectionMap A L σ (e (1 ⊗ₜ[k] t)) = e (1 ⊗ₜ[k] t) :=
          (congrArg (galoisGlobalSectionMap A L σ) (hp t)).trans
            ((galoisGlobalSectionMap_pullback A L σ t).trans (hp t).symm)
        calc
          _ = σ c • e (1 ⊗ₜ[k] t) := e.map_smul _ _
          _ = σ c • galoisGlobalSectionMap A L σ (e (1 ⊗ₜ[k] t)) := congrArg (σ c • ·) fixed.symm
          _ = galoisGlobalSectionMap A L σ (c • e (1 ⊗ₜ[k] t)) :=
            (galoisGlobalSectionMap_smul A L σ c _).symm
          _ = _ := congrArg (galoisGlobalSectionMap A L σ) (e.map_smul _ _).symm
    | add z₁ z₂ h₁ h₂ =>
        simp only [map_add]
        exact congrArg₂ (· + ·) h₁ h₂
  let z := e.symm s
  have hz (σ : K ≃ₐ[k] K) :
      TensorProduct.map σ.toAlgHom.toLinearMap (LinearMap.id : Γ₀[L] →ₗ[k] Γ₀[L]) z = z := by
    apply e.injective
    rw [equivariant]
    simpa only [z, LinearEquiv.apply_symm_apply] using hs σ
  obtain ⟨t, ht, unique⟩ := existsUnique_of_galoisInvariantTensor z hz
  have hez : e z = s := e.apply_symm_apply s
  refine ⟨t, ?_, ?_⟩
  · exact (hp t).symm.trans ((congrArg e ht).trans hez)
  · intro r hr
    apply unique
    apply e.injective
    exact (hp r).trans (hr.trans hez.symm)

end
end Fpt.MilneConstant.TateGraph
