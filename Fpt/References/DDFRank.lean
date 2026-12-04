import Fpt.Section01.Endomorphisms
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.CharP.Lemmas

/-! Polynomial pairing over the imperfect field κ(t), used to reduce arbitrary
arity to one in the finite existential rank argument of Daans--Dittmann--Fehm. -/
namespace Fpt.DDFRank
noncomputable section
open MvPolynomial
variable {k : Type} [Field k]

theorem intDegree_pow (x : RatFunc k) (n : ℕ) :
    (x ^ n).intDegree = (n : ℤ) * x.intDegree := by
  by_cases hx : x = 0
  · subst x
    cases n <;> simp [RatFunc.intDegree_zero, RatFunc.intDegree_one]
  · induction n with
    | zero => simp [RatFunc.intDegree_one]
    | succ n ih =>
      rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

theorem X_not_power (x : RatFunc k) {n : ℕ} (hn : 1 < n) : x^n ≠ RatFunc.X := by
  intro h
  have he := congrArg RatFunc.intDegree h
  rw [intDegree_pow,RatFunc.intDegree_X] at he
  have hd : (n : ℤ) ∣ (1 : ℤ) := ⟨_,he.symm⟩
  exact (Nat.not_dvd_of_pos_of_lt Nat.one_pos hn) (Int.natCast_dvd_natCast.mp hd)

def pair {R : Type*} [CommSemiring R] (p : ℕ) (t a b : R) := a^p+t*b^p

theorem pair_injective (p : ℕ) [hp : Fact p.Prime] [CharP k p] {a b c d : RatFunc k}
    (h : pair p RatFunc.X a b = pair p RatFunc.X c d) : a = c ∧ b = d := by
  have he : (a-c)^p = RatFunc.X*(d-b)^p := by
    rw [sub_pow_char,sub_pow_char]
    unfold pair at h
    linear_combination h
  by_cases hd : d = b
  · subst d
    have hh : a^p = c^p := add_right_cancel h
    exact ⟨(frobenius (RatFunc k) p).injective hh,rfl⟩
  · have hdb := pow_ne_zero p (sub_ne_zero.mpr hd)
    exact False.elim (X_not_power ((a-c)/(d-b)) hp.out.one_lt (by rw [div_pow,div_eq_iff hdb,he]))

def pack {R : Type*} [CommSemiring R] (p : ℕ) (t : R) :
    {n : ℕ} → (Fin n → R) → R
  | 0, _ => 0
  | _+1, x => pair p t (x 0) (pack p t (fun j => x j.succ))

theorem pack_injective (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ) :
    Function.Injective (@pack (RatFunc k) _ p RatFunc.X n) := by
  induction n with
  | zero => intro x y _; exact Subsingleton.elim x y
  | succ n ih =>
    intro x y h
    obtain ⟨h0,ht⟩ := pair_injective p h
    have h' := ih ht
    funext j
    refine Fin.cases h0 (fun i => congrFun h' i) j

theorem eval_pack {α : Type} {R : Type*} [CommRing R] (p : ℕ) (n : ℕ)
    (t : Term α) (x : Fin n → Term α) (v : α → R) :
    eval₂Hom (Int.castRingHom R) v (pack p t x) =
      pack p (eval₂Hom (Int.castRingHom R) v t) (fun j => eval₂Hom (Int.castRingHom R) v (x j)) := by
  induction n with
  | zero => simp [pack]
  | succ n ih => simp only [pack,pair,map_add,map_mul,map_pow,ih]

end
end Fpt.DDFRank
