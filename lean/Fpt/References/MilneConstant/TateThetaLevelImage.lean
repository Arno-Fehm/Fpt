import Fpt.References.MilneConstant.TateThetaLevelIsotropy
import Fpt.References.MilneConstant.TateThetaGeometricPoints
import Fpt.References.MilneConstant.TatePolarizedQuotient
import Fpt.References.MilneConstant.ThetaTranslationGluing

/-! From isotropic Tate lattices to the theta pairing of the geometric kernel. -/

namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj Scheme.Modules AddCommGroup
open TatePolarizedLattice
open scoped TensorProduct Pointwise

universe u
noncomputable section
set_option quotPrecheck false

variable {k K : Type u} [Field k] [CharP k 3] [Field K] [Algebra k K]
  [IsAlgClosed K] [IsSepClosure k K]
variable (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
local notation "Aₖ" => geometricConstantBaseChange (K := K) A
local notation "R" => ℤ_[2]
local notation "U" => tateModule 2 (Additive Kˣ)

variable (L : (geometricConstantBaseChange (K := K) A).left.Modules)
  [Scheme.Modules.IsInvertible L]

/-- The theta form on the geometric Tate module of the original group scheme. -/
def geometricThetaPairing (hsymm : Nonempty (overPullback ι[Aₖ] L ≅ L)) :
    T (Gp (K := K) A) →ₗ[R] T (Gp (K := K) A) →ₗ[R] U :=
  let e := (tateModule.congr (ℓ := 2) (geometricSections (K := K) A)).toLinearMap
  ((thetaTatePairing Aₖ L hsymm).compl₂ e).comp e

omit [CharP k 3] [IsAlgClosed K] [IsSepClosure k K] in
@[simp] theorem geometricThetaPairing_self
    (hsymm : Nonempty (overPullback ι[Aₖ] L ≅ L)) (x : T (Gp (K := K) A)) :
    geometricThetaPairing A L hsymm x x = 0 :=
  thetaTatePairing_self Aₖ L hsymm ((tateModule.congr (ℓ := 2) (geometricSections (K := K) A)) x)

variable {C : Over (Spec (.of k))} [GrpObj C] (i : C ⟶ A) [IsMonHom i]
local notation "iₖ" => (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).map i
local notation "J" => (kernelPointMap iₖ).range

omit [IsAbelianVariety A] in
/-- Identifying geometric points with sections takes the geometric image of the
subgroup inclusion to the range of its base-changed section homomorphism. -/
theorem geometricSections_mem_kernelRange_iff (x : Gp (K := K) A) :
    (geometricSections (K := K) A x).toMul ∈ J ↔
      ∃ z : GPoint (k := k) (K := K) ⟶ C, z ≫ i = x.toMul := by
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := hx
    let y := (geometricSections (K := K) C).symm (Additive.ofMul z)
    refine ⟨y.toMul, ?_⟩
    apply Additive.toMul.injective
    apply (geometricSections (K := K) A).injective
    apply Additive.toMul.injective
    change (geometricSections (K := K) A (onGeometricPoints (K := K) i y)).toMul =
      (geometricSections (K := K) A x).toMul
    rw [geometricSections_natural]
    have h : (geometricSections (K := K) C y).toMul = z :=
      congrArg Additive.toMul ((geometricSections (K := K) C).apply_symm_apply _)
    exact (congrArg (· ≫ iₖ) h).trans hz
  · rintro ⟨z, hz⟩
    refine ⟨(geometricSections (K := K) C (Additive.ofMul z)).toMul, ?_⟩
    change (geometricSections (K := K) C (Additive.ofMul z)).toMul ≫ iₖ = _
    rw [← geometricSections_natural]
    exact congrArg (fun p => (geometricSections (K := K) A (Additive.ofMul p)).toMul) hz

variable (W : Submodule ℚ_[2] (ℚ_[2] ⊗[R] T (Gp (K := K) A))) (n : ℕ)
variable (himage : ∀ x : Gp (K := K) A,
  x ∈ levelImage W n ↔ ∃ z : GPoint (k := k) (K := K) ⟶ C, z ≫ i = x.toMul)

include himage in
private theorem kernelRange_has_lift (x : J) :
    ∃ t ∈ integralLattice W, (geometricSections (K := K) A (t.val n)).toMul = x.val := by
  let p := (geometricSections (K := K) A).symm (Additive.ofMul x.val)
  have hp : (geometricSections (K := K) A p).toMul = x.val :=
    congrArg Additive.toMul ((geometricSections (K := K) A).apply_symm_apply _)
  have hx : (geometricSections (K := K) A p).toMul ∈ J := hp.symm ▸ x.property
  obtain ⟨t, ht, he⟩ := (mem_levelImage W n p).1
    ((himage p).2 ((geometricSections_mem_kernelRange_iff A i p).1 hx))
  exact ⟨t, ht, (congrArg (fun y => (geometricSections (K := K) A y).toMul) he).trans hp⟩

include himage in
/-- Integral isotropy forces triviality of the geometric theta pairing on the
actual kernel subgroup used in effective descent. -/
theorem exists_kernelRange_thetaIsotropic
    (hsymm : Nonempty (overPullback ι[Aₖ] L ≅ L))
    (hiso : ∀ x ∈ integralLattice W, ∀ y ∈ integralLattice W,
      geometricThetaPairing A L hsymm x y = 0) :
    ∃ ht : ∀ x : J, x.val ^ 2^n = 1, ∀ x y, thetaPairing J L (2^n) ht x y = 1 := by
  let e := tateModule.congr (ℓ := 2) (geometricSections (K := K) A)
  apply thetaPairing_trivial_of_tateLifts Aₖ L hsymm J n
    (e '' (integralLattice W : Set _))
  · intro x
    obtain ⟨t, ht, h⟩ := kernelRange_has_lift A i W n himage x
    exact ⟨e t, ⟨t, ht, rfl⟩, h⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    exact hiso s hs t ht

include himage in
/-- Rational isotropy already suffices for triviality on the geometric kernel. -/
theorem exists_kernelRange_thetaIsotropic_of_rational
    (hsymm : Nonempty (overPullback ι[Aₖ] L ≅ L))
    (hiso : ∀ x ∈ W, ∀ y ∈ W,
      LinearMap.BilinMap.baseChange ℚ_[2] (geometricThetaPairing A L hsymm) x y = 0) :
    ∃ ht : ∀ x : J, x.val ^ 2^n = 1, ∀ x y, thetaPairing J L (2^n) ht x y = 1 := by
  apply exists_kernelRange_thetaIsotropic A L i W n himage hsymm
  intro x hx y hy
  have hx' : x ∈ congruenceLattice W (0 : R) := by simpa [congruenceLattice] using hx
  have hy' : y ∈ congruenceLattice W (0 : R) := by simpa [congruenceLattice] using hy
  have h := pairing_mem_smul_of_rational_isotropy W (geometricThetaPairing A L hsymm)
    hiso 0 hx' hy'
  rw [zero_smul] at h
  exact (Submodule.mem_bot R).mp h

end
end Fpt.MilneConstant.TateGraph
