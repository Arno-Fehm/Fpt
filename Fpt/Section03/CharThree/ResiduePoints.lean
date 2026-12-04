import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The finite residue-field step for the characteristic-three quartic.
A coefficient test proves the square-class existence used in §3.3. If
q=18t+9, the coefficient of degree 7 in (aX⁴+X+1)^(q/2+1) is 2a,
whereas its coefficient of degree q+6 is zero. These two coefficients
cannot occur in a multiple of X^q-X of degree at most 2q+2. -/
namespace Fpt.CharThree
open Polynomial
noncomputable section

variable {k : Type*} [Field k] [CharP k 3]
private def f (a : k) : k[X] := C a * X^4 + X + 1

omit [CharP k 3] in
private theorem f_degree (a : k) : (f a).natDegree ≤ 4 := by
  unfold f
  apply (natDegree_add_le ..).trans (max_le ?_ (by simp))
  apply (natDegree_add_le ..).trans (max_le ?_ (by simp))
  exact (natDegree_C_mul_le a (X^4)).trans (by simp)

private def term (a : k) (i : ℕ) : k[X] := C a*X^i

private theorem fifth (a : k) :
    (f a)^5 =
      term 1 0 + term 2 1 + term 1 2 + term 1 3 +
      term (2*a+2) 4 + term (2*a+1) 5 + term (2*a) 7 +
      term (a^2+2*a) 8 + term (a^2) 11 + term (a^3) 12 +
      term (2*a^3) 13 + term (a^3) 14 + term (2*a^4) 16 +
      term (2*a^4) 17 + term (a^5) 20 := by
  simp only [f,term,map_add,map_mul,map_pow,map_ofNat,map_one]
  ring_nf
  have : CharP k[X] 3 := inferInstance
  reduce_mod_char!

omit [CharP k 3] in
private theorem term_coeff (a : k) (i n : ℕ) (H : k[X]) :
    (term a i * H).coeff n = a * (if i≤n then H.coeff (n-i) else 0) := by
  rw [term,mul_assoc,coeff_C_mul,coeff_X_pow_mul']

private theorem ninth_coeff (h : k[X]) (n : ℕ) :
    (h^9).coeff n = if 9 ∣ n then (h.coeff (n/9))^9 else 0 := by
  have he := map_iterateFrobenius_expand 3 h 2
  change (expand k 9 h).map (iterateFrobenius k 3 2) = h^9 at he
  rw [← he,coeff_map,coeff_expand (by decide : 0<9)]
  split <;> simp_all [iterateFrobenius_def]

private theorem seventh (a : k) (t : ℕ) :
    ((f a)^(9*t+5)).coeff 7 = 2*a := by
  rw [show 9*t+5 = 5+t*9 by omega,pow_add,pow_mul,fifth]
  simp only [add_mul,coeff_add,term_coeff,ninth_coeff]
  norm_num [f,coeff_zero_eq_eval_zero]

private theorem missing {q : ℕ} (hq : 20≤q+6) (hd : 9∣q) (a : k) (t : ℕ) :
    ((f a)^(9*t+5)).coeff (q+6) = 0 := by
  have vanish (v : k) (i : ℕ) (hi : i≤20) (hm : i%9 ≠ 6) :
      (term v i * ((f a)^t)^9).coeff (q+6) = 0 := by
    rw [term_coeff,ite_eq_left (by omega),ninth_coeff,ite_eq_right (by omega),mul_zero]
  rw [show 9*t+5 = 5+t*9 by omega,pow_add,pow_mul,fifth]
  simp (disch := decide) only [add_mul,coeff_add,vanish,add_zero]

private theorem card_shape [Fintype k] (hq : 16<Fintype.card k) :
    ∃ t : ℕ, Fintype.card k = 18*t+9 := by
  obtain ⟨n,_,hn⟩ := FiniteField.card k 3
  let n' : ℕ := n
  have hn' : Fintype.card k = 3^n' := hn
  have h₂ : 2≤n' := by
    by_contra! he
    rcases (show n'=0 ∨ n'=1 by omega) with hh | hh
    · rw [hh,pow_zero] at hn'; omega
    · rw [hh,pow_one] at hn'; omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h₂
  obtain ⟨t,ht⟩ := (show Odd (3^j) from (by decide : Odd 3).pow)
  refine ⟨t,?_⟩
  rw [hn',hj,pow_add,ht]
  omega

omit [CharP k 3] in
private theorem vanishing_dvd [Fintype k] {h : k[X]} (hh : ∀ x : k, h.eval x = 0) :
    (X^(Fintype.card k)-X : k[X]) ∣ h := by
  let q := Fintype.card k
  let d : k[X] := X^q-X
  have hq : 1<q := Fintype.one_lt_card
  have hd : d.Monic := (monic_X_pow q).sub_of_left (degree_lt_degree (by simpa using hq))
  have hdeg : d.natDegree=q := FiniteField.X_pow_card_sub_X_natDegree_eq k hq
  have hn : d≠1 := fun he => by simp [he] at hdeg; omega
  apply (modByMonic_eq_zero_iff_dvd hd).mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id
  · intro x
    have hx := congrArg (Polynomial.eval x) (modByMonic_add_div h d)
    simpa [d,q,FiniteField.pow_card,hh] using hx
  · exact (natDegree_modByMonic_lt h hd hn).trans_eq hdeg

/-- At every finite field of characteristic three with more than 16 elements
there is a nonzero ordinate on y² = c(a x⁴+x+1), for every nonzero c. -/
theorem exists_unit_square_quartic [Fintype k] (hq : 16<Fintype.card k)
    (c a : k) (hc : c ≠ 0) : ∃ x y : k, y ≠ 0 ∧ y^2 = c*(a*x^4+x+1) := by
  by_cases ha : a=0
  · exact ⟨c⁻¹-1,1,one_ne_zero,by simp [ha,hc]⟩
  obtain ⟨t,ht⟩ := card_shape hq
  let q := Fintype.card k
  have hq' : q=18*t+9 := ht
  have hq16 : 16<q := hq
  have htwo : (2 : k) ≠ 0 := fun h => by
    have hd := (CharP.cast_eq_zero_iff k 3 2).mp h
    omega
  let m := 9*t+5
  let H := C (c^m)*(f a)^m + C c*(f a)
  by_contra! h
  have hchar : ringChar k≠2 := by rw [ringChar.eq k 3]; decide
  have hz (x : k) : H.eval x=0 := by
    let y := c*(a*x^4+x+1)
    have hval : H.eval x = y^m+y := by simp [H,y,f,mul_pow]
    rw [hval]
    by_cases hy : y=0
    · simp [hy,m]
    have hs : ¬IsSquare y := by
      rintro ⟨z,hz⟩
      apply h x z
      · intro he
        simp [he] at hz
        exact hy hz
      · simpa [pow_two] using hz.symm
    have hm : m=q/2+1 := by dsimp [m]; omega
    rcases FiniteField.pow_dichotomy hchar hy with h₁|h₁
    · exact (hs ((FiniteField.isSquare_iff hchar hy).mpr h₁)).elim
    · rw [hm,pow_succ,h₁]; ring
  obtain ⟨B,hB⟩ := vanishing_dvd hz
  have H7 : H.coeff 7=c^m*(2*a) := by
    simp only [H,m,coeff_add,coeff_C_mul,seventh,
      coeff_eq_zero_of_natDegree_lt (show (f a).natDegree < 7 by have := f_degree a; omega),mul_zero,add_zero]
  have Hq : H.coeff (q+6)=0 := by
    have h0 := missing (by omega : 20≤q+6) (show 9∣q by exact ⟨2*t+1,by omega⟩) a t
    have hd := coeff_eq_zero_of_natDegree_lt (show (f a).natDegree<q+6 by have := f_degree a; omega)
    simp only [H,m,coeff_add,coeff_C_mul,h0,hd,mul_zero,add_zero]
  have hH : H≠0 := by
    intro he
    apply mul_ne_zero (pow_ne_zero m hc) (mul_ne_zero htwo ha)
    rw [← H7,he,coeff_zero]
  have hB0 : B≠0 := fun he => hH (by rw [hB,he,mul_zero])
  have hdeg : H.natDegree≤2*q+2 := by
    have hf := f_degree a
    apply (natDegree_add_le ..).trans (max_le ?_ ?_)
    · apply (natDegree_C_mul_le ..).trans
      rw [natDegree_pow]
      dsimp [m]
      nlinarith
    · exact (natDegree_C_mul_le ..).trans (by omega)
  have hq1 : 1<q := by omega
  have hdb := congrArg Polynomial.natDegree hB
  rw [natDegree_mul (FiniteField.X_pow_card_sub_X_ne_zero k hq1) hB0,
    FiniteField.X_pow_card_sub_X_natDegree_eq k hq1] at hdb
  have hsmall := congrArg (fun b : k[X] => b.coeff 7) hB
  have hlarge := congrArg (fun b : k[X] => b.coeff (q+6)) hB
  change H.coeff 7 = ((X^q-X)*B).coeff 7 at hsmall
  change H.coeff (q+6) = ((X^q-X)*B).coeff (q+6) at hlarge
  rw [H7,sub_mul,coeff_sub,coeff_X_pow_mul',ite_eq_right (by omega),coeff_X_mul] at hsmall
  rw [Hq,sub_mul,coeff_sub,coeff_X_pow_mul',ite_eq_left (by omega),show q+6-q=6 by omega,
    show q+6=q+5+1 by omega,coeff_X_mul,
    coeff_eq_zero_of_natDegree_lt (show B.natDegree<q+5 by omega),sub_zero] at hlarge
  exact mul_ne_zero (pow_ne_zero m hc) (mul_ne_zero htwo ha) (by simpa [← hlarge] using hsmall)

end
end Fpt.CharThree
