import Fpt.References.BrauerReciprocity.LocalSymbol
import Fpt.References.MilneTate.LocalHilbertPerfect

/-! The tame formula at finite primes of the rational function field and at infinity. -/
namespace Fpt.BrauerReciprocity
open Fpt.CompletedPlace Fpt.MilneTate IsLocalRing Polynomial
noncomputable section

section Complete
variable {K : Type*} [Field K] [Valued K Γ] [CompleteSpace K]
local notation "v" => (Valued.v : Valuation K Γ)
local notation "O" => integers K
local notation "κ" => ResidueField (integers K)

/-- In a complete discrete valuation ring of odd residue characteristic a
nonzero residue square lifts to a square of the corresponding unit. -/
theorem square_of_residue_square (hπ : ∃ t : K, v t = WithZero.exp (-1:ℤ))
    (h₂ : (2:κ) ≠ 0) (u : Oˣ) (hu : IsSquare (residueUnit v u : κ)) :
    IsSquare (fieldUnit v u : K) := by
  obtain ⟨x,hx⟩ := hu
  have hx₀ : x ≠ 0 := by
    rintro rfl
    simp at hx
  obtain ⟨a,ha⟩ := residue_surjective (R:=O) x
  let f : O[X] := X^2-C (u:O)
  have hs : v ((f.eval a : O):K) < 1 := (residue_zero_iff_value_lt_one v _).mp (by
    simp only [f,eval_sub,eval_pow,eval_X,eval_C,map_sub,map_pow,ha,sub_eq_zero]
    exact (pow_two x).trans hx.symm)
  have hder : residue O (f.derivative.eval a) ≠ 0 := by
    simpa only [f,derivative_sub,derivative_X_sq,derivative_C,sub_zero,eval_mul,eval_ofNat,
      eval_C,eval_X,map_mul,map_ofNat,ha] using mul_ne_zero h₂ hx₀
  have hd : v ((f.derivative.eval a : O):K) = 1 :=
    le_antisymm (f.derivative.eval a).property (not_lt.mp (fun h => hder ((residue_zero_iff_value_lt_one v _).mpr h)))
  obtain ⟨s,hs,_⟩ := hensel K hπ f (monic_X_pow_sub_C _ (by decide)) a hs hd
  have eq : s^2 = (u:O) := sub_eq_zero.mp (by simpa [f,IsRoot] using hs)
  exact ⟨(s:K),by simpa [pow_two] using (congrArg Subtype.val eq).symm⟩

end Complete

variable {k : Type} [Field k] [CharP k 3] [Finite k]
private local instance placeChar (P : Place k) : CharP (FieldAt P) 3 :=
  charP_of_injective_ringHom (inclusion P).injective 3

omit [CharP k 3] in
theorem finite_residue_at_place (P : Place k) : Finite (ResidueField (integers (FieldAt P))) := by
  cases P with
  | none => exact Fpt.MilneLocalEuler.finite_infinity_residue
  | some ν => exact finite_completed_residue ν

/-- The quadratic cup vanishes exactly when the residue of the tame symbol
is a square. Both the usual finite uniformizers and the reciprocal variable
at infinity have the prescribed normalized value. -/
theorem squareClassCup_zero_iff_tame_at_place (P : Place k)
    (π : (FieldAt P)ˣ) (hπ : Valued.v (π:FieldAt P) = WithZero.exp (-1:ℤ))
    (u w : (integers (FieldAt P))ˣ) (m n : ℤ) :
    letI := neZero_two_at_place P (FieldAt P)
    squareClassCup (FieldAt P) (QuotientGroup.mk (fieldUnit Valued.v u * π^m))
      (QuotientGroup.mk (fieldUnit Valued.v w * π^n)) = 0 ↔
      IsSquare (angularTame Valued.v u w m n : ResidueField (integers (FieldAt P))) := by
  let K := FieldAt P
  let O := integers K
  let κ := ResidueField O
  let : Finite κ := finite_residue_at_place P
  let : NeZero (2:K) := ⟨fun h => (by decide : ¬3∣2) ((CharP.cast_eq_zero_iff K 3 2).mp h)⟩
  let := neZero_two_at_place P K
  have three : (3:O) = 0 := Subtype.ext (CharP.cast_eq_zero K 3)
  have zero : (3:κ) = 0 := by simpa only [map_ofNat,map_zero] using congrArg (residue O) three
  have char := CharP.ringChar_of_prime_eq_zero (by decide : Nat.Prime 3) zero
  have h₂ : (2:κ) ≠ 0 := fun h => (by decide : (3:ℕ) ≠ 2) (char.symm.trans (CharP.ringChar_of_prime_eq_zero Nat.prime_two h))
  obtain ⟨B,hB⟩ := exists_hilbert_at_place P K
  exact squareClassCup_zero_iff_tame_square Valued.v (by rw [char]; decide) B hB π hπ
    (square_of_residue_square ⟨(π:K),hπ⟩ h₂) u w m n

end
end Fpt.BrauerReciprocity
