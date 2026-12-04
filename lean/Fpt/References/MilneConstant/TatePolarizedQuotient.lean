import Fpt.References.MilneConstant.TatePolarizedLattice
import Fpt.References.MilneConstant.TateGraphQuotient
import Fpt.References.MilneConstant.AlgebraicTateGenerators

/-! The finite torsion subgroup selected by Tate's congruence lattice. -/
namespace Fpt.MilneConstant.TatePolarizedLattice
open AddCommGroup
open scoped TensorProduct Pointwise
noncomputable section

section LevelImage
variable {p : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A]
local notation "R" => ℤ_[p]
local notation "Q" => ℚ_[p]
local notation "T" => tateModule p A

/-- The image of the intersection lattice at level (n), as a subgroup
of the original geometric point group. -/
def levelImage (W : Submodule Q (Q ⊗[R] T)) (n : ℕ) : AddSubgroup A :=
  (integralLattice W).toAddSubgroup.map
    ((AddSubgroup.torsionBy A ((p : ℤ)^n)).subtype.comp (tateModule.toTorsionBy p A n))

theorem mem_levelImage (W : Submodule Q (Q ⊗[R] T)) (n : ℕ) (x : A) :
    x ∈ levelImage W n ↔ ∃ t ∈ integralLattice W, t.val n = x := Iff.rfl

theorem levelImage_killed (W : Submodule Q (Q ⊗[R] T)) (n : ℕ) :
    ∀ x ∈ levelImage W n, (p : ℤ)^n • x = 0 := by
  intro x hx
  obtain ⟨t, _, rfl⟩ := (mem_levelImage W n x).mp hx
  exact tateModule.pow_zsmul_coe t n

private theorem mem_scaledTop_iff (n : ℕ) (t : T) :
    t ∈ (p : R)^n • (⊤ : Submodule R T) ↔ t.val n = 0 := by
  change t ∈ ((p : R)^n • (⊤ : Submodule R T)).toAddSubgroup ↔ _
  rw [← tateModule.ker_toTorsionBy, AddMonoidHom.mem_ker]
  exact ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩

/-- The congruence lattice is the full inverse image of the chosen
finite torsion subgroup under the level map. -/
theorem mem_congruenceLattice_iff_levelImage (W : Submodule Q (Q ⊗[R] T))
    (n : ℕ) (t : T) :
    t ∈ congruenceLattice W ((p : R)^n) ↔ t.val n ∈ levelImage W n := by
  rw [mem_levelImage]
  constructor
  · intro ht
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp ht
    refine ⟨v, hv, ?_⟩
    change v.val n = v.val n + w.val n
    rw [(mem_scaledTop_iff n w).mp hw, add_zero]
  · rintro ⟨v, hv, heq⟩
    refine Submodule.mem_sup.mpr ⟨v, hv, t - v, (mem_scaledTop_iff n (t - v)).mpr ?_, ?_⟩
    · change t.val n - v.val n = 0
      exact sub_eq_zero.mpr heq.symm
    · abel

/-- Stable rational subspaces give stable torsion subgroups. -/
theorem levelImage_stable (W : Submodule Q (Q ⊗[R] T)) (n : ℕ) (f : A →+ A)
    (stable : ∀ t ∈ W, (tateModule.map (ℓ := p) f).baseChange Q t ∈ W) :
    ∀ x ∈ levelImage W n, f x ∈ levelImage W n := by
  intro x hx
  obtain ⟨t, ht, he⟩ := (mem_levelImage W n x).mp hx
  refine (mem_levelImage W n (f x)).mpr
    ⟨tateModule.map (ℓ := p) f t, ?_, congrArg f he⟩
  have h := stable (toRational t) ht
  change (tateModule.map (ℓ := p) f).baseChange Q ((1 : Q) ⊗ₜ[R] t) ∈ W at h
  rw [LinearMap.baseChange_tmul] at h
  exact h

end LevelImage

/-- At (p=2), the actual reverse map on the quotient point group used
in the existing construction has Tate image (X_n). -/
theorem range_levelImage_reverse {A : Type*} [AddCommGroup A]
    (W : Submodule ℚ_[2] (ℚ_[2] ⊗[ℤ_[2]] tateModule 2 A)) (n : ℕ) :
    LinearMap.range (tateModule.map (ℓ := 2)
      (TateGraph.fromQuotient (levelImage W n) n (levelImage_killed W n))) =
        congruenceLattice W ((2 : ℤ_[2])^n) := by
  ext t
  rw [TateGraph.mem_range_fromQuotient_iff]
  simpa only [Nat.cast_ofNat] using (mem_congruenceLattice_iff_levelImage (p := 2) W n t).symm

section AbelianVariety
open CategoryTheory CategoryTheory.MonObj AlgebraicGeometry
universe u
variable {k K : Type u} [Field k] [CharP k 3] [Field K] [Algebra k K]
  [IsAlgClosed K] [IsSepClosure k K]
variable (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
local notation "T" => TateGraph.T (TateGraph.Gp (K := K) A)
local notation "V" => ℚ_[2] ⊗[ℤ_[2]] T

/-- In the actual geometric two-adic Tate module, the index is
(2^{ndim A}). The rank comes from geometric torsion of (A). -/
theorem geometric_card_quotient_maximal_isotropic (B : LinearMap.BilinForm ℚ_[2] V)
    (alt : B.IsAlt) (perfect : B.Nondegenerate)
    (W : Submodule ℚ_[2] V) (isotropic : ∀ x ∈ W, ∀ y ∈ W, B x y = 0)
    (maximal : ∀ W' : Submodule ℚ_[2] V, W ≤ W' →
      (∀ x ∈ W', ∀ y ∈ W', B x y = 0) → W' ≤ W)
    (n : ℕ) :
    Nat.card (T ⧸ congruenceLattice W ((2 : ℤ_[2])^n)) =
      2^(n * IsAbelianVariety.dim A) := by
  obtain ⟨e⟩ := TateGraph.geometric_tate_basis (K := K) A
  have : Module.Free ℤ_[2] T := Module.Free.of_equiv e.symm
  have : Module.Finite ℤ_[2] T := Module.Finite.equiv e.symm
  apply card_quotient_maximal_isotropic B alt perfect W isotropic maximal
  simpa using e.finrank_eq

end AbelianVariety

end
end Fpt.MilneConstant.TatePolarizedLattice
