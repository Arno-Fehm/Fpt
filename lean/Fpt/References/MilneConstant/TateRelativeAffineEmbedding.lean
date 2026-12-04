import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Algebra.MvPolynomial.Eval

/-! Affine chart of a relative embedding from module generators. -/

namespace Fpt.MilneConstant

open CategoryTheory AlgebraicGeometry Scheme

universe u

/-- Sections spanning the coordinate algebra as a module over the affine base give a closed
immersion into affine space over that base. -/
theorem exists_relative_affine_closedImmersion_of_span {X Y : Scheme.{u}} [IsAffine X]
    (f : X ⟶ Y) {I : Type u} (v : I → Γ(X, ⊤))
    (hspan : letI := f.appTop.hom.toAlgebra
      Submodule.span Γ(Y, ⊤) (Set.range v) = ⊤) :
    ∃ j : X ⟶ Spec (.of (MvPolynomial I Γ(Y, ⊤))), IsClosedImmersion j ∧
      j ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) = f ≫ Y.toSpecΓ := by
  let := f.appTop.hom.toAlgebra
  let p := MvPolynomial.aeval (R := Γ(Y, ⊤)) v
  have hspan' : Submodule.span Γ(Y, ⊤) (Set.range v) ≤
      (Algebra.adjoin Γ(Y, ⊤) (Set.range v)).toSubmodule :=
    Submodule.span_le.mpr Algebra.subset_adjoin
  have hadj : Algebra.adjoin Γ(Y, ⊤) (Set.range v) = ⊤ := by
    apply top_unique
    intro r hr
    exact hspan' (hspan.symm ▸ Submodule.mem_top)
  have hrange : p.range = ⊤ := (MvPolynomial.aeval_range v).trans hadj
  have hp : Function.Surjective p := fun a => by
    have ha : a ∈ p.range := by rw [hrange]; trivial
    exact ha
  let P := CommRingCat.ofHom p.toRingHom
  have : IsClosedImmersion (Spec.map P) := IsClosedImmersion.spec_of_surjective P hp
  have hc : CommRingCat.ofHom (MvPolynomial.C : Γ(Y, ⊤) →+* MvPolynomial I Γ(Y, ⊤)) ≫ P =
      f.appTop := by
    ext r
    exact MvPolynomial.aeval_C v r
  refine ⟨X.toSpecΓ ≫ Spec.map P, inferInstance, ?_⟩
  rw [Category.assoc, ← Spec.map_comp, hc, ← Scheme.toSpecΓ_naturality]

end Fpt.MilneConstant
