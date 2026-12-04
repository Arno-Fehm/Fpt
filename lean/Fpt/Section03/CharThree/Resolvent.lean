import Fpt.Section03.CharThree.SignFields
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! At a simple sign prime the cubic resolvent is Eisenstein. Its lack of
roots excludes the remaining possible quadratic factorizations of the quartic. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial

def cubicResolvent {R : Type*} [CommRing R] (a : R) : R[X] :=
  X^3 + (C (-a)*X+C (-a))

theorem cubicResolvent_monic {R : Type*} [CommRing R] [Nontrivial R] (a : R) :
    (cubicResolvent a).Monic :=
  monic_X_pow_add (degree_linear_lt.trans (by norm_num))

theorem cubicResolvent_degree {R : Type*} [CommRing R] [Nontrivial R] (a : R) :
    (cubicResolvent a).natDegree=3 := by
  rw [cubicResolvent,natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · have hlinear : (C (-a)*X+C (-a) : R[X]).natDegree≤1 := natDegree_linear_le
    simpa using hlinear.trans_lt (by decide : 1<3)

@[simp] theorem cubicResolvent_isRoot {R : Type*} [CommRing R] (a z : R) :
    (cubicResolvent a).IsRoot z ↔ z^3=a*(z+1) := by
  simp only [IsRoot.def,cubicResolvent,eval_add,eval_pow,eval_X,eval_C,eval_mul]
  constructor <;> intro h <;> linear_combination h

private theorem simple_prime_no_cubic_root {R : Type*} [CommRing R] [IsDomain R] {a P z : R}
    (hP : Prime P) (ha : P ∣ a) (hs : ¬P^2 ∣ a) : z^3≠a*(z+1) := by
  intro h
  have hz : P∣z := hP.dvd_of_dvd_pow (h ▸ dvd_mul_of_dvd_left ha _)
  have hz' : ¬P∣z+1 := fun hh => hP.not_isUnit <| isUnit_of_dvd_one (by simpa using dvd_sub hh hz)
  obtain ⟨r,hr⟩ := hz
  obtain ⟨s,hs'⟩ := ha
  have hh : P∣s*(z+1) := by
    apply (mul_dvd_mul_iff_left hP.ne_zero).mp
    refine ⟨P*r^3,?_⟩
    calc P*(s*(z+1)) = z^3 := by rw [h,hs']; ring
         _ = P*P*(P*r^3) := by rw [hr]; ring
  obtain ⟨t,ht⟩ := (hP.dvd_mul.mp hh).resolve_right hz'
  exact hs ⟨t,by rw [hs',ht]; ring⟩

variable {k : Type} [Field k]

theorem resolvent_irreducible {a P : k[X]} (hP : Irreducible P)
    (ha : P ∣ a) (hs : ¬P^2 ∣ a) : Irreducible (cubicResolvent (algebraMap k[X] (RatFunc k) a)) := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [cubicResolvent_degree]; decide)
  intro z hz
  have he := (cubicResolvent_isRoot _ _).1 hz
  have hint : IsIntegral k[X] z := ⟨cubicResolvent a,cubicResolvent_monic _,by
    simpa [cubicResolvent,IsRoot.def] using hz⟩
  obtain ⟨u,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  apply simple_prime_no_cubic_root (z := u) hP.prime ha hs
  apply IsFractionRing.injective k[X] (RatFunc k)
  simpa using he

/-- The sum of the two constant coefficients of a factorization into
monic quadratics is a root of the standard cubic resolvent. -/
theorem resolved_pairing {K : Type*} [CommRing K] {a b c d A : K}
    (h₁ : a+c=1) (h₂ : b+d+a*c=0) (h₃ : a*d+b*c=0) (h₄ : b*d=A) :
    (b+d)^3-4*A*(b+d)-A=0 := by
  calc (b+d)^3-4*A*(b+d)-A = (b+d+a*c)*(b-d)^2-(a*d+b*c)*(a*b+c*d) := by
         rw [← h₄]
         linear_combination b*d*(a+c+1)*h₁
       _ = 0 := by rw [h₂,h₃]; ring

theorem reciprocal_natDegree {R : Type*} [CommRing R] [Nontrivial R] (a : R) :
    (reciprocalPolynomial a).natDegree=4 := by
  rw [reciprocalPolynomial,add_assoc,natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · rw [natDegree_X_pow_add_C,natDegree_X_pow]; decide

theorem quadratic_pairing {K : Type*} [Field K] {a : K} {f g : K[X]}
    (hf : f.Monic) (hg : g.Monic) (df : f.natDegree=2) (dg : g.natDegree=2)
    (h : f*g=reciprocalPolynomial a) :
    (f.coeff 0+g.coeff 0)^3-4*a*(f.coeff 0+g.coeff 0)-a=0 := by
  have f₂ : f.coeff 2=1 := df ▸ hf.coeff_natDegree
  have g₂ : g.coeff 2=1 := dg ▸ hg.coeff_natDegree
  have f₃ : f.coeff 3=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have g₃ : g.coeff 3=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have H (i : ℕ) := congrArg (fun p : K[X] => p.coeff i) h
  have h₀ := H 0
  have h₁ := H 1
  have h₂ := H 2
  have h₃ := H 3
  simp only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i*g.coeff j),Finset.sum_range_succ,
    Finset.sum_range_zero,Nat.reduceSub,f₂,g₂,f₃,g₃,reciprocalPolynomial,coeff_add,coeff_X_pow,coeff_C] at h₀ h₁ h₂ h₃
  norm_num at h₀ h₁ h₂ h₃
  apply resolved_pairing (a := f.coeff 1) (c := g.coeff 1)
  · linear_combination h₃
  · linear_combination h₂
  · linear_combination h₁
  · exact h₀

/-- A simple sign prime implies that the reciprocal quartic is irreducible
over the rational function field. -/
theorem reciprocal_irreducible [CharP k 3] {l P : k[X]} (hP : Irreducible P) (hsep : P.Separable)
    (ha : P ∣ 1+l^2) (hs : ¬P^2 ∣ 1+l^2) :
    Irreducible (reciprocalPolynomial (algebraMap k[X] (RatFunc k) (1+l^2))) := by
  let a := algebraMap k[X] (RatFunc k) (1+l^2)
  let f := reciprocalPolynomial a
  have hd : f.natDegree=4 := reciprocal_natDegree _
  have hder := derivative_ne_zero_of_simple_sign_prime hP hsep ha hs
  have hres := resolvent_irreducible hP ha hs
  apply (reciprocal_monic a).irreducible_iff_natDegree'.2
  refine ⟨fun hh => by have hh' := congrArg natDegree hh; rw [reciprocal_natDegree,natDegree_one] at hh'; contradiction,?_⟩
  intro F G hF hG heq hdG
  change G.natDegree ∈ Finset.Ioc 0 (f.natDegree/2) at hdG
  rw [hd,Finset.mem_Ioc] at hdG
  have hsum := congrArg natDegree heq
  rw [hF.natDegree_mul hG,reciprocal_natDegree] at hsum
  have h4 : (4 : RatFunc k)=1 := by linear_combination (CharP.cast_eq_zero (RatFunc k) 3)
  rcases show G.natDegree=1 ∨ G.natDegree=2 by omega with h1|h2
  · let z := -(G.coeff 0)
    have hh := congrArg (Polynomial.eval z) heq
    apply no_rational_quartic_root l hder z
    have hgz : G.eval z=0 := by
      conv_lhs => rw [hG.eq_X_add_C h1]
      simp [z]
    rw [eval_mul,hgz,mul_zero] at hh
    simpa [z,reciprocalPolynomial,a,add_assoc] using hh.symm
  · have hp := quadratic_pairing hF hG (by omega) h2 heq
    rw [h4] at hp
    let z := F.coeff 0+G.coeff 0
    have hz : (cubicResolvent a).IsRoot z := (cubicResolvent_isRoot a z).2 (by dsimp [z]; linear_combination hp)
    have hnone : (cubicResolvent a).roots=0 := (irreducible_iff_roots_eq_zero_of_degree_le_three
      (by rw [cubicResolvent_degree]; decide) (by rw [cubicResolvent_degree])).1 hres
    have hz' := (mem_roots (cubicResolvent_monic a).ne_zero).2 hz
    simp [hnone] at hz'

end
end Fpt.CharThree
