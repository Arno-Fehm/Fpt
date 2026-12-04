import Fpt.Section03.General.PlaceRestriction
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Valuation.Integral

/-! Arithmetic Frobenius on finite levels of the separable closure
of a completed function-field place. -/
namespace Fpt.CompletedPlace
noncomputable section
open Fpt.LocalRamification IsLocalRing

/-- A finite extension mapped to a separable closure of a larger base
is contained in a finite local Galois level. -/
theorem finite_level_containing {F₀ F L₀ T : Type*}
    [Field F₀] [Field F] [Field L₀] [Field T] [Algebra F₀ F] [Algebra F T]
    [Algebra F₀ T] [IsScalarTower F₀ F T] [IsGalois F T] [Algebra F₀ L₀]
    [FiniteDimensional F₀ L₀] (j : L₀ →ₐ[F₀] T) :
    ∃ M : FiniteGaloisIntermediateField F T, ∀ x : L₀, j x ∈ M.toIntermediateField := by
  let b := Module.finBasis F₀ L₀
  let X := Set.range (fun i => j (b i))
  let M := FiniteGaloisIntermediateField.adjoin F X
  refine ⟨M, fun x => ?_⟩
  rw [← b.sum_repr x, map_sum]
  apply M.toIntermediateField.sum_mem
  intro i _
  rw [Algebra.smul_def, map_mul, j.commutes, IsScalarTower.algebraMap_apply F₀ F T]
  exact M.toIntermediateField.mul_mem (M.toIntermediateField.algebraMap_mem _)
    (FiniteGaloisIntermediateField.subset_adjoin F X (Set.mem_range_self i))

private theorem exists_valuation_frobenius {F M Γ Δ : Type*}
    [Field F] [Field M] [Algebra F M] [IsGalois F M] [Finite Gal(M/F)]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]
    (v : Valuation F Γ) (w : Valuation M Δ) [Finite (ResidueField w.integer)]
    (invariant : ∀ (g : Gal(M/F)) (x : M), w (g x) = w x)
    (extend : ∀ a : F,
      (w (algebraMap F M a) ≤ 1 ↔ v a ≤ 1) ∧ (w (algebraMap F M a) = 1 ↔ v a = 1)) :
    ∃ g : Gal(M/F), ∀ x : ResidueField w.integer,
      residueAction w invariant g x = x^(Nat.card (ResidueField v.integer)) := by
  let A := v.integer
  let B := w.integer
  let j : A →+* B :=
    { toFun := fun x => ⟨algebraMap F M (x : F), (extend (x : F)).1.mpr x.property⟩
      map_one' := Subtype.ext (map_one (algebraMap F M))
      map_mul' := fun x y => Subtype.ext (map_mul (algebraMap F M) (x : F) (y : F))
      map_zero' := Subtype.ext (map_zero (algebraMap F M))
      map_add' := fun x y => Subtype.ext (map_add (algebraMap F M) (x : F) (y : F)) }
  let : Algebra A B := j.toAlgebra
  let G := Gal(M/F)
  let action := integersAction w invariant
  let : MulSemiringAction G B := MulSemiringAction.compHom B action
  let : SMulCommClass G A B := ⟨fun g a b => Subtype.ext (by
    change g (algebraMap F M (a : F) * (b : M)) = algebraMap F M (a : F) * g (b : M)
    rw [map_mul, g.commutes])⟩
  let : Algebra.IsInvariant A B G := ⟨fun b fixed => by
    have fix (g : G) : g (b : M) = b := congrArg Subtype.val (fixed g)
    obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (b : M)).mpr fix
    have aint : v a ≤ 1 := (extend a).1.mp (by rw [ha]; exact b.property)
    exact ⟨⟨a, aint⟩, Subtype.ext ha⟩⟩
  let Q := maximalIdeal B
  have contract : Q.under A = maximalIdeal A := by
    ext a
    change j a ∈ maximalIdeal B ↔ a ∈ maximalIdeal A
    rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    change w (algebraMap F M (a : F)) < 1 ↔ v (a : F) < 1
    simp only [lt_iff_le_and_ne]
    exact and_congr (extend (a : F)).1 (not_congr (extend (a : F)).2)
  let : Finite (B ⧸ Q) := ‹Finite (ResidueField w.integer)›
  obtain ⟨g, hg⟩ := IsArithFrobAt.exists_of_isInvariant A G Q
  refine ⟨g, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (I:=Q) x
  change residueAction w invariant g (residue B z) = _
  rw [residueAction_apply]
  change Ideal.Quotient.mk Q (action g z) =
    (Ideal.Quotient.mk Q z)^(Nat.card (ResidueField A))
  rw [← map_pow, Ideal.Quotient.eq]
  have h := hg z
  change action g z - z^(Nat.card (A ⧸ Q.under A)) ∈ Q at h
  rwa [contract] at h

private theorem exists_lift_valuation_frobenius {F M T Γ Δ : Type*}
    [Field F] [Field M] [Field T] [Algebra F M] [Algebra F T] [Algebra M T]
    [IsScalarTower F M T] [IsGalois F M] [Normal F T] [Finite Gal(M/F)]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]
    (v : Valuation F Γ) (w : Valuation M Δ) [Finite (ResidueField w.integer)]
    (invariant : ∀ (g : Gal(M/F)) (x : M), w (g x) = w x)
    (extend : ∀ a : F,
      (w (algebraMap F M a) ≤ 1 ↔ v a ≤ 1) ∧ (w (algebraMap F M a) = 1 ↔ v a = 1)) :
    ∃ u : Gal(T/F), ∀ x : ResidueField w.integer,
      residueAction w invariant (AlgEquiv.restrictNormalHom M u) x =
        x^(Nat.card (ResidueField v.integer)) := by
  obtain ⟨g, hg⟩ := exists_valuation_frobenius v w invariant extend
  obtain ⟨u, hu⟩ := AlgEquiv.restrictNormalHom_surjective (E:=T) (K₁:=M) g
  exact ⟨u, fun x => hu ▸ hg x⟩

variable {k : Type} [Field k] [Finite k] (ν : FinitePlace k)
local notation "K" => FieldAt (some ν : Place k)
local notation "S" => SeparableClosure K

/-- Arithmetic Frobenius on the residue field of a finite local Galois
level lifts to the absolute Galois group of the completion. -/
theorem level_arithmetic_frobenius (M : FiniteGaloisIntermediateField K S) :
    ∃ u : Gal(S/K), ∀ x : ResidueField (levelVal ν M).integer,
      levelResidue ν M u x = x^(Nat.card (ResidueField (integers K))) := by
  exact exists_lift_valuation_frobenius (T:=S) (Valued.v : Valuation K Fpt.CompletedPlace.Γ)
    (levelVal ν M) (level_invariant ν M) (level_extends ν M)

end
end Fpt.CompletedPlace
