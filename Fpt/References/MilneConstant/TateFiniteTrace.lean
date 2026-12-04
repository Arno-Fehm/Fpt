import WeilConjectures.AlgebraicGeometry.FiniteLocallyFreeNormCharts
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Trace.Basic

/-! Coherent traces on affine charts of a finite morphism. -/

namespace Fpt.MilneConstant

open CategoryTheory AlgebraicGeometry TensorProduct

universe u

private theorem trace_tmul_one {R A S : Type*} [CommRing R] [CommRing A] [CommRing S]
    [Algebra R A] [Algebra R S] [Module.Free R S] [Module.Finite R S] (a : S) :
    Algebra.trace A (A ⊗[R] S) (1 ⊗ₜ[R] a) = algebraMap R A (Algebra.trace R S a) := by
  rw [Algebra.trace_apply, ← Algebra.baseChange_lmul, LinearMap.trace_baseChange,
    Algebra.trace_apply]

/-- Restriction of the coherent algebra trace along an inclusion of affine opens, when the
section algebra on the larger affine open is free. -/
theorem finite_trace_restrict_affine {X Y : Scheme.{u}} (s : Y ⟶ X) [IsFinite s]
    {B C : X.Opens} (hB : IsAffineOpen B) (hC : IsAffineOpen C) (hCB : C ≤ B)
    (hfree : letI := (s.app B).hom.toAlgebra
      Module.Free Γ(X, B) Γ(Y, s ⁻¹ᵁ B)) (a : Γ(Y, s ⁻¹ᵁ B)) :
    X.presheaf.map (homOfLE hCB).op
      (letI := (s.app B).hom.toAlgebra; Algebra.trace Γ(X, B) Γ(Y, s ⁻¹ᵁ B) a) =
      (letI := (s.app C).hom.toAlgebra
       Algebra.trace Γ(X, C) Γ(Y, s ⁻¹ᵁ C)
         (Y.presheaf.map (homOfLE (s.preimage_mono hCB)).op a)) := by
  have H : IsPullback (𝟙 Y) s s (𝟙 X) := IsPullback.of_id_fst
  have hpo := (isIso_pushoutSection_iff H (UY := s ⁻¹ᵁ C) (by simpa using hCB) le_rfl
    (by simp [inf_eq_right.mpr (s.preimage_mono hCB)])).mp
    (isIso_pushoutSection_of_isAffineOpen H (UY := s ⁻¹ᵁ C) (by simpa using hCB) le_rfl
      (by simp [inf_eq_right.mpr (s.preimage_mono hCB)]) hB hC (hB.preimage s))
  have hpo' : IsPushout (s.app B) (X.presheaf.map (homOfLE hCB).op)
      (Y.presheaf.map (homOfLE (s.preimage_mono hCB)).op) (s.app C) := by
    rw [← Scheme.Hom.app_eq_appLE, ← Scheme.Hom.app_eq_appLE] at hpo
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app] at hpo
    erw [Category.id_comp, Category.id_comp] at hpo
    exact hpo
  let : Algebra Γ(X, B) Γ(Y, s ⁻¹ᵁ B) := (s.app B).hom.toAlgebra
  let : Algebra Γ(X, B) Γ(X, C) := (X.presheaf.map (homOfLE hCB).op).hom.toAlgebra
  let : Algebra Γ(Y, s ⁻¹ᵁ B) Γ(Y, s ⁻¹ᵁ C) :=
    (Y.presheaf.map (homOfLE (s.preimage_mono hCB)).op).hom.toAlgebra
  let : Algebra Γ(X, C) Γ(Y, s ⁻¹ᵁ C) := (s.app C).hom.toAlgebra
  let : Algebra Γ(X, B) Γ(Y, s ⁻¹ᵁ C) :=
    (s.app B ≫ Y.presheaf.map (homOfLE (s.preimage_mono hCB)).op).hom.toAlgebra
  have : IsScalarTower Γ(X, B) Γ(Y, s ⁻¹ᵁ B) Γ(Y, s ⁻¹ᵁ C) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower Γ(X, B) Γ(X, C) Γ(Y, s ⁻¹ᵁ C) :=
    IsScalarTower.of_algebraMap_eq' (by
      change (s.app B ≫ Y.presheaf.map _).hom = (X.presheaf.map _ ≫ s.app _).hom
      rw [s.naturality]
      rfl)
  have : Module.Free Γ(X, B) Γ(Y, s ⁻¹ᵁ B) := hfree
  have : Module.Finite Γ(X, B) Γ(Y, s ⁻¹ᵁ B) := s.finite_app B hB
  have : Algebra.IsPushout Γ(X, B) Γ(Y, s ⁻¹ᵁ B) Γ(X, C) Γ(Y, s ⁻¹ᵁ C) :=
    CommRingCat.isPushout_iff_isPushout.mp hpo'
  have : Algebra.IsPushout Γ(X, B) Γ(X, C) Γ(Y, s ⁻¹ᵁ B) Γ(Y, s ⁻¹ᵁ C) :=
    Algebra.IsPushout.symm inferInstance
  let e := Algebra.IsPushout.equiv Γ(X, B) Γ(X, C) Γ(Y, s ⁻¹ᵁ B) Γ(Y, s ⁻¹ᵁ C)
  have he : e (1 ⊗ₜ a) = Y.presheaf.map (homOfLE (s.preimage_mono hCB)).op a := by
    simp only [e, Algebra.IsPushout.equiv_tmul, map_one, one_mul]
    rfl
  rw [← he, Algebra.trace_eq_of_algEquiv e, trace_tmul_one]
  rfl

end Fpt.MilneConstant
