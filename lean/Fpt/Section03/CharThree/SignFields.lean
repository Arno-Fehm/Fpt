import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.Tactic

/-! The characteristic-three reciprocal quartic. A simple sign prime forces
the absence of rational roots by differentiating its polynomial equation. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial
variable {k : Type} [Field k] [CharP k 3]

/-- In any polynomial solution of z⁴+z³+1+l²=0, the formal derivative
of l vanishes. The coprime factor z³ divides l′, whose degree is too small. -/
theorem derivative_vanishes_of_quartic_root (z l : k[X]) (h : z^4+z^3+1+l^2=0) :
    derivative l=0 := by
  by_contra hn
  have h3 : (3 : k[X])=0 := CharP.cast_eq_zero _ 3
  have htwo : (2 : k[X]) = -1 := by linear_combination h3
  have hc : IsCoprime z l := ⟨-(z^3+z^2),-l,by linear_combination -h⟩
  have he : z^3*(z+1)+(1+l^2)=0 := by linear_combination h
  have hd := congrArg derivative he
  simp only [derivative_add,derivative_mul,derivative_pow,derivative_one,derivative_zero,
    Nat.reduceSub,Nat.cast_ofNat,map_ofNat,h3,htwo,zero_mul,zero_add,add_zero,pow_one,neg_one_mul] at hd
  have hz : z^3 ∣ l*derivative l := ⟨derivative z,by linear_combination -hd⟩
  have hdvd : z^3 ∣ derivative l := hc.pow_left.dvd_of_dvd_mul_left hz
  have hlo := natDegree_le_of_dvd hdvd hn
  have hld : l.natDegree≠0 := fun hx => hn (by rw [eq_C_of_natDegree_eq_zero hx,derivative_C])
  have hlt := natDegree_derivative_lt hld
  have heq : l^2 = -(z^4+z^3+1) := by linear_combination h
  have hhi : (l^2).natDegree ≤ 4*z.natDegree := by
    rw [heq,natDegree_neg]
    apply natDegree_add_le_of_degree_le _ (by simp)
    apply natDegree_add_le_of_degree_le <;> simp [natDegree_pow]
    omega
  rw [natDegree_pow] at hhi hlo
  omega

def reciprocalPolynomial {R : Type*} [CommRing R] (a : R) : R[X] := X^4+X^3+C a

theorem reciprocal_monic {R : Type*} [CommRing R] [Nontrivial R] (a : R) :
    (reciprocalPolynomial a).Monic := by
  rw [reciprocalPolynomial,add_assoc]
  apply monic_X_pow_add
  apply lt_of_le_of_lt (degree_add_le _ _)
  apply max_lt
  · simp
    norm_num
  · exact lt_of_le_of_lt degree_C_le (by norm_num)

theorem no_rational_quartic_root (l : k[X]) (hl : derivative l≠0) (z : RatFunc k) :
    z^4+z^3+1+(algebraMap k[X] (RatFunc k) l)^2≠0 := by
  intro hz
  let f := reciprocalPolynomial (1+l^2)
  have hint : IsIntegral k[X] z := ⟨f,reciprocal_monic _,by simpa [f,reciprocalPolynomial,add_assoc] using hz⟩
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  apply hl (derivative_vanishes_of_quartic_root y l _)
  apply (IsFractionRing.injective k[X] (RatFunc k))
  simpa using hz

omit [CharP k 3] in
/-- A simple factor of 1+l² forces l′≠0. The nonzero derivative of the
irreducible factor holds over every perfect constant field. -/
theorem derivative_ne_zero_of_simple_sign_prime {l P : k[X]} (hP : Irreducible P)
    (hsep : P.Separable) (hdiv : P ∣ 1+l^2) (hsimple : ¬P^2 ∣ 1+l^2) : derivative l≠0 := by
  intro h
  obtain ⟨q,hq⟩ := hdiv
  have hd := congrArg derivative hq
  simp only [derivative_add,derivative_one,derivative_pow,h,mul_zero,add_zero,derivative_mul] at hd
  have hpq : P ∣ derivative P * q := ⟨-derivative q,by linear_combination -hd⟩
  have hq' : P ∣ q := (hP.prime.dvd_mul.mp hpq).resolve_left (fun hpd =>
    hP.not_isUnit ((separable_def P).mp hsep |>.isUnit_of_dvd hpd))
  obtain ⟨r,hr⟩ := hq'
  exact hsimple ⟨r,by rw [hq,hr]; ring⟩

end
end Fpt.CharThree
