import Fpt.References.MilneConstant.TatePolarizedSubgroupQuotient
import Fpt.References.MilneConstant.GraphQuotientDegree
import Fpt.References.MilneConstant.TateLevelImageOrder
import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomFinrankCompFinrankEqConst

/-! Degrees of the two isogenies in Tate's maximal-isotropic construction. -/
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
local notation "V" => Q ⊗[R] T (Gp (K := K) A)
local notation "g" => IsAbelianVariety.dim A

set_option maxHeartbeats 600000 in
/-- The forward degree for an arbitrary rational subspace, without a
maximality or nondegeneracy hypothesis on a pairing. -/
theorem levelImage_isogeny_degree (W : Submodule Q V) (n : ℕ)
    {B : Over (Spec (.of k))} [GrpObj B] [IsAbelianVariety B]
    (q : A ⟶ B) (v : B ⟶ A) [IsIsogeny q] [IsIsogeny v]
    (hqv : q ≫ v = (𝟙 A)^(2^n))
    (hker : (onGeometricPoints (K := K) q).ker = levelImage W n) :
    isogenyDegree q = Nat.card (levelImage W n) := by
  have : IsFinite q.left := IsIsogeny.isFinite q
  have : IsFinite v.left := IsIsogeny.isFinite v
  have : Flat q.left := IsIsogeny.flat q
  have : Flat v.left := IsIsogeny.flat v
  have coprime : ¬ 3 ∣ (2 : ℕ)^n := fun h =>
    (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have : Etale (q.left ≫ v.left) := by
    change Etale (q ≫ v).left
    rw [hqv]
    exact etale_npow_id 3 _ _ (by positivity) coprime
  have : FormallyUnramified q.left := FormallyUnramified.of_comp q.left v.left
  have := LocallyOfFiniteType.isLocallyNoetherian B.hom
  have : Etale q.left := Etale.of_formallyUnramified_of_flat _
  rw [isogenyDegree_eq_card_kernel (K := K) q, hker]

set_option maxHeartbeats 600000 in
/-- The reverse degree follows by multiplying ranks in the composite ([2^n]). -/
theorem levelImage_isogeny_degrees (W : Submodule Q V) (n : ℕ)
    {B : Over (Spec (.of k))} [GrpObj B] [IsAbelianVariety B]
    (q : A ⟶ B) (v : B ⟶ A) [IsIsogeny q] [IsIsogeny v]
    (hqv : q ≫ v = (𝟙 A)^(2^n))
    (hker : (onGeometricPoints (K := K) q).ker = levelImage W n)
    (order : Nat.card (levelImage W n) = 2^(n*g)) :
    isogenyDegree q = 2^(n*g) ∧ isogenyDegree v = 2^(n*g) := by
  have : IsFinite q.left := IsIsogeny.isFinite q
  have : IsFinite v.left := IsIsogeny.isFinite v
  have : Flat q.left := IsIsogeny.flat q
  have : Flat v.left := IsIsogeny.flat v
  have hq := (levelImage_isogeny_degree A W n q v hqv hker).trans order
  refine ⟨hq, ?_⟩
  let a : A.left := Classical.choice inferInstance
  have hcomp := Scheme.Hom.finrank_comp_of_finrank_eq_const q.left v.left
    (isogenyDegree q) (IsIsogeny.finrank_eq q) a
  change (q ≫ v).left.finrank a = isogenyDegree q * v.left.finrank a at hcomp
  have : IsIsogeny ((𝟙 A)^(2^n)) := isIsogeny_npow_id (2^n) (by positivity)
  rw [hqv, IsIsogeny.finrank_eq ((𝟙 A)^(2^n)) a, IsIsogeny.finrank_eq v a,
    isogenyDegree_npow_id (A := A) _ (by positivity), hq] at hcomp
  have hpow : ((2 : ℕ)^n)^(2*g) = 2^(n*g) * 2^(n*g) := by
    rw [two_mul, pow_add, ← pow_mul]
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ)^(n*g))
    (hcomp.symm.trans hpow)

/-- The quotient with its exact kernel, Tate image and both isogeny degrees. -/
theorem exists_levelImage_quotient_degrees (W : Submodule Q V)
    (stable : ∀ (σ : K ≃ₐ[k] K) x, x ∈ W →
      (tateModule.map (pointAction A σ)).baseChange Q x ∈ W) (n : ℕ)
    (order : Nat.card (levelImage W n) = 2^(n*g)) :
    ∃ (B : Over (Spec (.of k))) (_ : GrpObj B) (_ : IsAbelianVariety B)
      (q : A ⟶ B) (v : B ⟶ A) (_ : IsIsogeny q) (_ : IsIsogeny v),
      q ≫ v = (𝟙 A)^(2^n) ∧ v ≫ q = (𝟙 B)^(2^n) ∧
      (onGeometricPoints (K := K) q).ker = levelImage W n ∧
      LinearMap.range (tateModule.map (ℓ := 2) (onGeometricPoints (K := K) v)) =
        congruenceLattice W ((2 : R)^n) ∧
      isogenyDegree q = 2^(n*g) ∧ isogenyDegree v = 2^(n*g) := by
  obtain ⟨B, hg, hab, q, v, hq, hv, hqv, hvq, ker, image⟩ :=
    exists_levelImage_quotient A W stable n
  exact ⟨B, hg, hab, q, v, hq, hv, hqv, hvq, ker, image,
    levelImage_isogeny_degrees A W n q v hqv ker order⟩

/-- The two isogenies from a stable maximal isotropic subspace have degree
(2^{ndim A}), with the order obtained from its saturated level subgroup. -/
theorem exists_maximal_isotropic_quotient_degrees (form : LinearMap.BilinForm Q V)
    (alt : form.IsAlt) (perfect : form.Nondegenerate)
    (W : Submodule Q V) (isotropic : ∀ x ∈ W, ∀ y ∈ W, form x y = 0)
    (maximal : ∀ W' : Submodule Q V, W ≤ W' →
      (∀ x ∈ W', ∀ y ∈ W', form x y = 0) → W' ≤ W)
    (stable : ∀ (σ : K ≃ₐ[k] K) x, x ∈ W →
      (tateModule.map (pointAction A σ)).baseChange Q x ∈ W) (n : ℕ) :
    ∃ (B : Over (Spec (.of k))) (_ : GrpObj B) (_ : IsAbelianVariety B)
      (q : A ⟶ B) (v : B ⟶ A) (_ : IsIsogeny q) (_ : IsIsogeny v),
      q ≫ v = (𝟙 A)^(2^n) ∧ v ≫ q = (𝟙 B)^(2^n) ∧
      (onGeometricPoints (K := K) q).ker = levelImage W n ∧
      LinearMap.range (tateModule.map (ℓ := 2) (onGeometricPoints (K := K) v)) =
        congruenceLattice W ((2 : R)^n) ∧
      isogenyDegree q = 2^(n*g) ∧ isogenyDegree v = 2^(n*g) := by
  obtain ⟨e⟩ := geometric_tate_basis (K := K) A
  have : Module.Free R (T (Gp (K := K) A)) := Module.Free.of_equiv e.symm
  have : Module.Finite R (T (Gp (K := K) A)) := Module.Finite.equiv e.symm
  have rankT : Module.finrank R (T (Gp (K := K) A)) = 2*g := by
    simpa using e.finrank_eq
  have rankV : Module.finrank Q V = 2*g := Module.finrank_baseChange.trans rankT
  have rankW := finrank_of_maximal_isotropic form alt perfect W isotropic maximal g rankV
  have order : Nat.card (levelImage W n) = 2^(n*g) := by
    rw [card_levelImage, rankW]
  exact exists_levelImage_quotient_degrees A W stable n order

end
end Fpt.MilneConstant.TateGraph
