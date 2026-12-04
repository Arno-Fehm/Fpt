import Fpt.References.MilneCasselsTate.RationalSquareClasses
import Fpt.References.MilneLocalEuler.QuadraticCharacters
import Fpt.References.MilneSelmer.RootValuations

/-! The scalar factor of inverse Shapiro uses at most the allowed finite
valuation parities and one constant square class. -/
namespace Fpt.MilneCasselsTate
open Fpt.CompletedPlace Fpt.MilneSelmer Fpt.MilneLocalEuler
open IsDedekindDomain Polynomial
noncomputable section

variable {k : Type} [Field k] [CharP k 3] [Finite k]
local notation "F" => RatFunc k
local notation "Sg" => SeparableClosure (RatFunc k)
private local instance : NeZero (2 : Sg) :=
  ⟨fun h => by have := (CharP.cast_eq_zero_iff Sg 3 2).mp h; omega⟩

/-- Inertia-trivial quadratic characters of the rational function field
have even finite valuation away from their allowed support. -/
theorem scalarClass_mem_evenOutside (B : Set (FinitePlace k)) (χ : QuadraticCharacter F Sg)
    (fixes : ∀ ν : FinitePlace k, ν ∉ B →
      ∀ g : absoluteInertia ν, χ (placeRestriction ν g.val) = 1) :
    (squareClassCharacterEquiv (S := Sg)).symm χ ∈ evenOutside F B := by
  let q := squareClassCharacterEquiv (K := F) (S := Sg)
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective _ (q.symm χ)
  change QuotientGroup.mk a = q.symm χ at ha
  rw [← ha]
  intro ν hν
  let p : Fpt.Place k := some ν
  let Kv := FieldAt p
  let Ks := SeparableClosure Kv
  let i := inclusion p
  let : Algebra F Kv := i.toAlgebra
  let : Algebra F Ks := ((algebraMap Kv Ks).comp i).toAlgebra
  obtain ⟨j,hj⟩ := fieldRestriction_embedding i
  let : NeZero ((2 : ℕ) : Sg) := ⟨by exact_mod_cast (NeZero.ne (2 : Sg))⟩
  obtain ⟨t,ht⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap F Sg (a : F)) 2
  have char_eq : quadraticCharacterMap (S := Sg) a = χ := by
    rw [← q.apply_symm_apply χ, ← ha]
    rfl
  have root_fixed (g : absoluteInertia ν) : placeRestriction ν g.val t = t := by
    have h := quadraticCharacterMap_on_root a t ht (placeRestriction ν g.val)
    rw [char_eq, fixes ν hν g, map_one, Units.val_one, one_mul] at h
    exact h
  let e := (algebraMap Kv Ks).comp i
  have hroot : (j t) ^ 2 = e (a:F) := by
    rw [← map_pow, ht]
    exact j.commutes _
  obtain ⟨b,hb⟩ := global_value_square_of_inertia_fixes_root ν e
    (fun x => by change e x = _; rfl) a (j t) hroot (fun g hg =>
      (hj g.val t).symm.trans (congrArg j (root_fixed ⟨g.val,hg⟩)))
  let v := (localAbsoluteVal ν).comap e
  have agree (x : F) : j (algebraMap F Sg x) = e x := j.commutes x
  have center : Centered ν v := by
    constructor
    · intro x
      change localAbsoluteVal ν (e (algebraMap k[X] F x)) ≤ 1
      rw [← agree]
      exact (spectral_center_base ν agree x).1
    · intro x
      change localAbsoluteVal ν (e (algebraMap k[X] F x)) < 1 ↔ x ∈ ν.asIdeal
      rw [← agree]
      exact (spectral_center_base ν agree x).2
  have he : v (a:F) = v (b:F)^2 := by
    apply NNReal.eq
    change (localAbsoluteVal ν (e (a:F)) : ℝ) = ((localAbsoluteVal ν (e (b:F))) ^ 2 : NNReal)
    rw [NNReal.coe_pow, localAbsoluteVal_spectral, localAbsoluteVal_spectral]
    exact hb
  apply valuation_mod_two_of_square ν a
  exact ⟨ν.valuation F (b:F), (center.adic_value_square a b he).trans (pow_two _)⟩

end
end Fpt.MilneCasselsTate
