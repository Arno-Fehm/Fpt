import Fpt.References.MilneConstant.FiniteEtaleFrobenius
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! The Frobenius full-faithfulness result on actual affine schemes over a
finite field. In particular it applies when the source is the spectrum of
the coordinate algebra of a finite étale torsion subgroup scheme. -/

namespace Fpt.MilneConstant.FiniteEtale
open CategoryTheory AlgebraicGeometry
noncomputable section
universe u
variable {k Ω : Type u} [Field k] [Fintype k] [Field Ω] [Algebra k Ω]
  [IsGalois k Ω] [Algebra.IsAlgebraic k Ω] [IsSepClosed Ω]
variable {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
local notation "φ" => FiniteField.frobeniusAlgEquivOfAlgebraic k Ω

abbrev affine (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] :
    Over (Spec (.of k)) := Over.mk (Spec.algebraMap k A)

def affineHomEquiv : (affine k B ⟶ affine k A) ≃ (A →ₐ[k] B) :=
  let e : (affine k B ⟶ affine k A) ≃
      {f : Spec (.of B) ⟶ Spec (.of A) // f ≫ Spec.algebraMap k A = Spec.algebraMap k B} :=
    { toFun := fun f => ⟨f.left, Over.w f⟩
      invFun := fun f => Over.homMk f.1 f.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  e.trans Spec.homEquivAlgHom

omit [Fintype k] in
theorem affineHomEquiv_comp {D : Type u} [CommRing D] [Algebra k D]
    (g : affine k D ⟶ affine k B) (f : affine k B ⟶ affine k A) :
    affineHomEquiv (g ≫ f) = (affineHomEquiv g).comp (affineHomEquiv f) := by
  ext a
  exact ConcreteCategory.congr_hom (Spec.preimage_comp g.left f.left) a

variable [Finite B] [Algebra.Etale k B]

/-- Every map of geometric points commuting with Frobenius comes from a
unique morphism of the finite étale source to the affine target. -/
def affineHomEquivFrobenius : (affine k B ⟶ affine k A) ≃
    {u : (B →ₐ[k] Ω) → (A →ₐ[k] Ω) // ∀ ψ, u (φ • ψ) = φ • u ψ} :=
  affineHomEquiv.trans algHomEquiv

theorem affineHomEquivFrobenius_apply (f : affine k B ⟶ affine k A) (ψ : B →ₐ[k] Ω) :
    (affineHomEquivFrobenius (Ω := Ω) f).1 ψ = ψ.comp (affineHomEquiv f) := rfl

/-- Morphisms from a finite étale affine scheme are distinguished by their
values on all geometric points. -/
theorem hom_ext (f g : affine k B ⟶ affine k A)
    (h : ∀ p : affine k Ω ⟶ affine k B, p ≫ f = p ≫ g) : f = g := by
  apply (affineHomEquivFrobenius (Ω := Ω)).injective
  apply Subtype.ext
  funext ψ
  obtain ⟨p,rfl⟩ := affineHomEquiv.surjective ψ
  change (affineHomEquiv p).comp (affineHomEquiv f) = (affineHomEquiv p).comp (affineHomEquiv g)
  rw [← affineHomEquiv_comp, ← affineHomEquiv_comp, h p]

end
end Fpt.MilneConstant.FiniteEtale
