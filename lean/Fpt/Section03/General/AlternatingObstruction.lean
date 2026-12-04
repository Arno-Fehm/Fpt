import Fpt.Section03.General.Kummer
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Tactic

/-! The finite two-primary obstruction in Section 3.1. A finite abelian
two-group with at most two elements killed by two is cyclic. A cyclic
group with a nondegenerate alternating pairing is trivial. -/
namespace Fpt.Selmer
noncomputable section
open Fpt.Kummer QuotientAddGroup

variable {S D : Type*} [AddCommGroup S] [AddCommGroup D]

/-- For a finite abelian group the kernel of multiplication by two has
the same size as its cokernel. -/
theorem card_modTwo (S : Type*) [AddCommGroup S] [Finite S] :
    Nat.card (modTwo S) = Nat.card (torsionTwo S) := by
  let f := nsmulAddMonoidHom (α := S) 2
  change Nat.card (S ⧸ f.range) = Nat.card f.ker
  refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := f.range)) ?_
  rw [←AddSubgroup.index_eq_card,AddSubgroup.index_mul_card,AddSubgroup.card_ker_mul_card_range]

private theorem trivial_of_double_injective
    (primary : ∀ x : S, ∃ n : ℕ, (2^n : ℕ) • x = 0)
    (hinj : Function.Injective (nsmulAddMonoidHom (α := S) 2)) : Subsingleton S := by
  have kill (n : ℕ) (x : S) (hx : (2^n : ℕ) • x = 0) : x=0 := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      apply ih
      apply hinj
      change 2 • ((2^n : ℕ) • x) = 2 • (0 : S)
      simpa only [←mul_nsmul,pow_succ,nsmul_zero] using hx
  refine ⟨fun x y => ?_⟩
  obtain ⟨m,hm⟩ := primary x
  obtain ⟨n,hn⟩ := primary y
  exact (kill m x hm).trans (kill n y hn).symm

theorem cyclic_of_small_two_torsion [Finite S]
    (primary : ∀ x : S, ∃ n : ℕ, (2^n : ℕ) • x = 0)
    (small : Nat.card (torsionTwo S) ≤ 2) : IsAddCyclic S := by
  let π := mk' (nsmulAddMonoidHom (α := S) 2).range
  have hdiv : Nat.card (modTwo S) ∣ 2 := by
    have hp := Nat.card_pos (α := modTwo S)
    rw [←card_modTwo] at small
    rcases (by omega : Nat.card (modTwo S)=1 ∨ Nat.card (modTwo S)=2) with h|h <;> simp [h]
  let : IsAddCyclic (modTwo S) := isAddCyclic_of_card_dvd_prime (p := 2) hdiv
  obtain ⟨a,ha⟩ := IsAddCyclic.exists_generator (α := modTwo S)
  obtain ⟨g,rfl⟩ := (mk'_surjective _) a
  let P := AddSubgroup.zmultiples g
  let ρ := mk' P
  have hp (x : S) : ∃ b : S, ρ x = 2 • ρ b := by
    obtain ⟨m,hm⟩ := ha (π x)
    have hm' : π (x-m • g) = 0 := by
      rw [map_sub,map_zsmul]
      exact sub_eq_zero.mpr hm.symm
    obtain ⟨b,hb⟩ := (eq_zero_iff _).mp hm'
    change 2 • b = x-m • g at hb
    refine ⟨b,?_⟩
    have hρ : ρ (m • g) = 0 := (eq_zero_iff _).mpr ⟨m,rfl⟩
    have he := congrArg ρ hb
    simpa [map_nsmul,map_sub,hρ] using he.symm
  have surj : Function.Surjective (nsmulAddMonoidHom (α := S ⧸ P) 2) := by
    intro x
    obtain ⟨b,rfl⟩ := mk'_surjective _ x
    obtain ⟨w,hw⟩ := hp b
    exact ⟨ρ w,hw.symm⟩
  have triv : Subsingleton (S ⧸ P) := trivial_of_double_injective (fun x => by
    obtain ⟨b,rfl⟩ := mk'_surjective _ x
    obtain ⟨n,hn⟩ := primary b
    exact ⟨n,by rw [←map_nsmul,hn,map_zero]⟩) (Finite.injective_iff_surjective.mpr surj)
  refine ⟨g,fun x => ?_⟩
  exact (eq_zero_iff x).mp (triv.elim _ _)

/-- This uses the alternating law on the whole two-primary group.
The restriction of that pairing to its subgroup of elements of order
at most two need not be nondegenerate. -/
theorem alternating_small_two_torsion [Finite S]
    (primary : ∀ x : S, ∃ n : ℕ, (2^n : ℕ) • x=0)
    (B : S →+ S →+ D) (alt : ∀ x, B x x=0)
    (nd : ∀ x, (∀ y, B x y=0) → x=0)
    (small : Nat.card (torsionTwo S) ≤ 2) : Subsingleton S := by
  let := cyclic_of_small_two_torsion primary small
  obtain ⟨g,hg⟩ := IsAddCyclic.exists_generator (α := S)
  have zero (x : S) : x=0 := by
    apply nd
    intro y
    obtain ⟨m,rfl⟩ := hg x
    obtain ⟨n,rfl⟩ := hg y
    simp [map_zsmul,alt]
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

/-- A Selmer group of order two surjecting onto the two-torsion of a
finite alternating two-primary obstruction therefore has zero obstruction. -/
theorem line_obstruction {T : Type*} [AddCommGroup T] [Finite S]
    (s : T →+ torsionTwo S) (hs : Function.Surjective s) (card : Nat.card T=2)
    (primary : ∀ x : S, ∃ n : ℕ, (2^n : ℕ) • x=0)
    (B : S →+ S →+ D) (alt : ∀ x, B x x=0) (nd : ∀ x, (∀ y, B x y=0) → x=0) : Subsingleton S := by
  have : Finite T := Nat.finite_of_card_ne_zero (by omega)
  apply alternating_small_two_torsion primary B alt nd
  exact card ▸ Nat.card_le_card_of_surjective _ hs

end
end Fpt.Selmer
