import Fpt.References.MilneConstant.FiniteEtaleStableSubgroup
import Fpt.References.MilneConstant.TatePolarizedQuotient
import Fpt.References.MilneConstant.QuotientIsogenies

/-! The finite étale subgroup schemes and quotient isogenies of the
maximal-isotropic Tate construction. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj AddCommGroup
open TatePolarizedLattice
open scoped TensorProduct
universe u
noncomputable section
set_option quotPrecheck false

variable {k K : Type u} [Field k] [CharP k 3] [Field K] [Algebra k K]
  [IsAlgClosed K] [IsSepClosure k K]
variable (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
local notation "R" => ℤ_[2]
local notation "Q" => ℚ_[2]
local notation "P" => GPoint (k := k) (K := K)
local notation "V" => Q ⊗[R] T (Gp (K := K) A)

set_option maxHeartbeats 600000 in
/-- The stable level image of the intersection lattice is realized by a
finite étale subgroup of the abelian variety. -/
theorem exists_levelImage_subgroup (W : Submodule Q V)
    (stable : ∀ (σ : K ≃ₐ[k] K) x, x ∈ W →
      (tateModule.map (pointAction A σ)).baseChange Q x ∈ W) (n : ℕ) :
    ∃ (H : Over (Spec (.of k))) (_ : GrpObj H) (i : H ⟶ A),
      IsFiniteEtale H.hom ∧ IsMonHom i ∧ Mono i ∧ i ≫ (𝟙 A)^(2^n) = 1 ∧
      ∀ x : Gp (K := K) A, x ∈ levelImage W n ↔ ∃ z : P ⟶ H, z ≫ i = x.toMul := by
  let X := torsionSubgroupScheme A (2^n)
  let j : X ⟶ A := torsionSubgroupScheme.ι A (2^n)
  have : IsFiniteEtale X.hom := torsion_two_power_etale A n
  let f := onGeometricPoints (K := K) j
  let S : Subgroup (P ⟶ X) := {
    carrier := {x | f (Additive.ofMul x) ∈ levelImage W n}
    one_mem' := by
      change f 0 ∈ levelImage W n
      rw [map_zero]
      exact AddSubgroup.zero_mem _
    mul_mem' := fun {x y} hx hy => by
      change f (Additive.ofMul x + Additive.ofMul y) ∈ levelImage W n
      rw [map_add]
      exact AddSubgroup.add_mem _ hx hy
    inv_mem' := fun {x} hx => by
      change f (-Additive.ofMul x) ∈ levelImage W n
      rw [map_neg]
      exact AddSubgroup.neg_mem _ hx }
  have hstable (σ : K ≃ₐ[k] K) (x : P ⟶ X) (hx : x ∈ S) :
      geometricBaseAut σ ≫ x ∈ S := by
    change Additive.ofMul ((geometricBaseAut σ ≫ x) ≫ j) ∈ levelImage W n
    rw [Category.assoc]
    exact levelImage_stable W n (pointAction A σ) (stable σ) _ hx
  obtain ⟨H, hg, inc, hfinite, hhom, hmono, _, e, he⟩ :=
    finiteEtale_realizes_stable_subgroup X S hstable
  let : GrpObj H := hg
  let i := inc ≫ j
  have kills : i ≫ (𝟙 A)^(2^n) = 1 := by
    change (inc ≫ torsionSubgroupScheme.ι A (2^n)) ≫ (𝟙 A)^(2^n) = 1
    rw [Category.assoc, MonObj.comp_pow, Category.comp_id, torsionSubgroupScheme.ι_pow,
      MonObj.comp_one]
  refine ⟨H, hg, i, hfinite, inferInstance, inferInstance, kills, ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨t, ht, htx⟩ := (mem_levelImage W n x).mp hx
    let p : P ⟶ X := atLevel A n t
    have hp : p ≫ j = x.toMul :=
      (atLevel_ι A n t).trans (congrArg Additive.toMul htx)
    have hpS : p ∈ S := by
      change Additive.ofMul (p ≫ j) ∈ levelImage W n
      rwa [hp]
    let z := e.symm ⟨p, hpS⟩
    refine ⟨z, ?_⟩
    change z ≫ inc ≫ j = x.toMul
    rw [← Category.assoc, ← he z]
    change (e (e.symm ⟨p, hpS⟩)).val ≫ j = x.toMul
    rw [e.apply_symm_apply]
    exact hp
  · rintro ⟨z, hz⟩
    have hp := (e z).property
    change Additive.ofMul ((e z).val ≫ j) ∈ levelImage W n at hp
    rw [he, Category.assoc, ← show i = inc ≫ j from rfl, hz] at hp
    exact hp

/-- A presentation of the kernel pair by the translations of the finite
étale subgroup representing the specified torsion points. -/
def PresentsLevelImage {B : Over (Spec (.of k))} (q : A ⟶ B) (W : Submodule Q V) (n : ℕ) : Prop :=
  ∃ (H : Over (Spec (.of k))) (_ : GrpObj H) (i : H ⟶ A),
    IsFiniteEtale H.hom ∧ IsMonHom i ∧ Mono i ∧ i ≫ (𝟙 A)^(2^n) = 1 ∧
    IsPullback (snd H A).left (translateBy i).left q.left q.left ∧
    ∀ x : Gp (K := K) A, x ∈ levelImage W n ↔ ∃ z : P ⟶ H, z ≫ i = x.toMul

set_option maxHeartbeats 1000000 in
/-- The stable lattice gives an isogeny and its kernel pair over the ground field. -/
theorem exists_levelImage_quotient_presented (W : Submodule Q V)
    (stable : ∀ (σ : K ≃ₐ[k] K) x, x ∈ W →
      (tateModule.map (pointAction A σ)).baseChange Q x ∈ W) (n : ℕ) :
    ∃ (B : Over (Spec (.of k))) (_ : GrpObj B) (_ : IsAbelianVariety B)
      (q : A ⟶ B) (v : B ⟶ A) (_ : IsIsogeny q) (_ : IsIsogeny v),
      q ≫ v = (𝟙 A)^(2^n) ∧ v ≫ q = (𝟙 B)^(2^n) ∧
      (onGeometricPoints (K := K) q).ker = levelImage W n ∧
      LinearMap.range (tateModule.map (ℓ := 2) (onGeometricPoints (K := K) v)) =
        congruenceLattice W ((2 : R)^n) ∧ PresentsLevelImage A q W n := by
  obtain ⟨H, hgH, i, hfinite, hhom, hmono, kills, image⟩ :=
    exists_levelImage_subgroup A W stable n
  let : GrpObj H := hgH
  have : IsFiniteEtale H.hom := hfinite
  have : IsMonHom i := hhom
  have : Mono i := hmono
  obtain ⟨B, q, _, hfinq, hflatq, hfpq, hsurq, ker, ⟨coeq⟩⟩ :=
    finite_subgroup_quotient A H i
  have : IsFinite q.left := hfinq
  have : Flat q.left := hflatq
  have : LocallyOfFinitePresentation q.left := hfpq
  have : Surjective q.left := hsurq
  have : Epi q.left := Flat.epi_of_flat_of_surjective _
  obtain ⟨v, hqv, _⟩ := quotient_desc_morphism i q coeq ((𝟙 A)^(2^n)) kills
  obtain ⟨hgB, hmonq⟩ := scheme_quotient_group_law i q ker
  let : GrpObj B := hgB
  have habB : IsAbelianVariety B := isAbelianVariety_quotient q
  have : IsMonHom q := hmonq
  have : IsMonHom (q ≫ v) := by rw [hqv]; infer_instance
  have : Flat (q ⊗ₘ q).left := tensor_property (@Flat) q q inferInstance inferInstance
  have : Surjective (q ⊗ₘ q).left := tensor_surjective q q
  have : Epi (q ⊗ₘ q).left := Flat.epi_of_flat_of_surjective _
  have : Epi (q ⊗ₘ q) := Over.epi_of_epi_left _
  have : IsMonHom v := {
    one_hom := by simpa only [← Category.assoc, IsMonHom.one_hom] using IsMonHom.one_hom (q ≫ v)
    mul_hom := by
      apply (cancel_epi (q ⊗ₘ q)).mp
      rw [← Category.assoc, ← IsMonHom.mul_hom q, Category.assoc, IsMonHom.mul_hom (q ≫ v),
        tensorHom_comp_tensorHom_assoc] }
  obtain ⟨qIso, vIso, hvq⟩ := isogeny_reverse q v (by positivity) hqv
  have kerq : (onGeometricPoints (K := K) q).ker = levelImage W n := by
    ext x
    rw [AddMonoidHom.mem_ker, ← Additive.toMul.injective.eq_iff]
    change x.toMul ≫ q = 1 ↔ _
    rw [← MonObj.one_comp (X := P) q, eq_comm, same_quotient_point_iff i q ker, image x]
    simp only [_root_.one_mul]
  let e : (Gp (K := K) A ⧸ levelImage W n) ≃+ Gp (K := K) B :=
    (QuotientAddGroup.quotientAddEquivOfEq kerq.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective (onGeometricPoints (K := K) q)
        (surjective_onGeometricPoints q))
  let reverse := TateGraph.fromQuotient (levelImage W n) n (levelImage_killed W n)
  have point_eq (x : Gp (K := K) A ⧸ levelImage W n) :
      onGeometricPoints v (e x) = reverse x := by
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective (levelImage W n) x
    apply Additive.toMul.injective
    change (z.toMul ≫ q) ≫ v = ((2 : ℤ)^n • z).toMul
    rw [Category.assoc, hqv, MonObj.comp_pow, Category.comp_id]
    change z.toMul^(2^n : ℕ) = z.toMul^((2 : ℤ)^n)
    norm_cast
  let eT := tateModule.congr (ℓ := 2) e
  have atTate (t : T (Gp (K := K) A ⧸ levelImage W n)) :
      tateModule.map (onGeometricPoints v) (eT t) = tateModule.map reverse t := by
    apply Subtype.ext
    exact funext fun j => point_eq (t.val j)
  have range :
      LinearMap.range (tateModule.map (ℓ := 2) (onGeometricPoints (K := K) v)) =
        LinearMap.range (tateModule.map (ℓ := 2) reverse) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := eT.surjective y
      exact ⟨z, (atTate z).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨eT z, atTate z⟩
  exact ⟨B, hgB, habB, q, v, qIso, vIso, hqv, hvq, kerq,
    range.trans (range_levelImage_reverse W n), H, hgH, i, hfinite, hhom, hmono, kills, ker, image⟩

/-- The quotient with its exact kernel on points and the Tate image of its reverse. -/
theorem exists_levelImage_quotient (W : Submodule Q V)
    (stable : ∀ (σ : K ≃ₐ[k] K) x, x ∈ W →
      (tateModule.map (pointAction A σ)).baseChange Q x ∈ W) (n : ℕ) :
    ∃ (B : Over (Spec (.of k))) (_ : GrpObj B) (_ : IsAbelianVariety B)
      (q : A ⟶ B) (v : B ⟶ A) (_ : IsIsogeny q) (_ : IsIsogeny v),
      q ≫ v = (𝟙 A)^(2^n) ∧ v ≫ q = (𝟙 B)^(2^n) ∧
      (onGeometricPoints (K := K) q).ker = levelImage W n ∧
      LinearMap.range (tateModule.map (ℓ := 2) (onGeometricPoints (K := K) v)) =
        congruenceLattice W ((2 : R)^n) := by
  obtain ⟨B, hg, ha, q, v, hq, hv, hqv, hvq, ker, image, _⟩ :=
    exists_levelImage_quotient_presented A W stable n
  exact ⟨B, hg, ha, q, v, hq, hv, hqv, hvq, ker, image⟩

end
end Fpt.MilneConstant.TateGraph
