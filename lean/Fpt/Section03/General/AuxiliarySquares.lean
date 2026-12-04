import Fpt.References.RosenSplitPrimes
import Fpt.Section03.CharThree.WildCubic
import Fpt.Section03.CharThree.LocalPoints

/-! The even-degree monic generator supplied by prime selection is an
actual square in the completion at infinity and at each of the listed
finite bad places. -/
namespace Fpt.Rosen
noncomputable section
open Polynomial Fpt.CompletedPlace Fpt.CharThree
variable {k : Type} [Field k] [CharP k 3]

theorem local_square_of_residue {P Q : Polynomial k} (hq : Irreducible Q)
    (unit : ¬Q∣P) (hs : IsSquare (AdjoinRoot.mk Q P)) :
    IsSquare (polynomialMap (some (primePlace hq) : Place k) P) := by
  classical
  let := Fact.mk hq
  let : CharP (AdjoinRoot Q) 3 := charP_of_injective_algebraMap (algebraMap k (AdjoinRoot Q)).injective 3
  let ν := primePlace hq
  let R := AdjoinRoot.mk Q
  obtain ⟨s,hs⟩ := hs
  obtain ⟨r,rfl⟩ := AdjoinRoot.mk_surjective s
  have hP : R P≠0 := fun h => unit (AdjoinRoot.mk_eq_zero.mp h)
  have hr : R r≠0 := fun h => hP (hs.trans (by change R r*R r=0; rw [h,zero_mul]))
  let f : Polynomial (Polynomial k) := X^2-C P
  have root : Ideal.Quotient.mk ν.asIdeal (f.eval r)=0 := by
    change R (f.eval r)=0
    simp only [f,eval_sub,eval_pow,eval_X,eval_C,map_sub,map_pow]
    exact sub_eq_zero.mpr (by simpa [pow_two] using hs.symm)
  have deriv : Ideal.Quotient.mk ν.asIdeal (f.derivative.eval r)≠0 := by
    change R (f.derivative.eval r)≠0
    have two : (2 : AdjoinRoot Q)≠0 := fun h => (by decide : ¬3∣2)
      ((CharP.cast_eq_zero_iff (AdjoinRoot Q) 3 2).mp h)
    have h2 : R 2=(2:AdjoinRoot Q) := map_ofNat R 2
    simpa [f,derivative_pow,h2] using mul_ne_zero two hr
  obtain ⟨w,hw,_⟩ := finite_hensel ν f (monic_X_pow_sub_C _ (by decide)) r root deriv
  have diff : w^2-polynomialMap (some ν) P=0 := by simpa [f] using hw
  exact ⟨w,by simpa only [pow_two] using (sub_eq_zero.mp diff).symm⟩

theorem monic_even_square_at_infinity {P : Polynomial k} (hm : P.Monic)
    (hi : Irreducible P) (he : Even P.natDegree) :
    IsSquare (polynomialMap (none : Place k) P) := by
  obtain ⟨m,h⟩ := he
  have hd : 0<P.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hi)
  have sm : (X^m : k[X])≠0 := pow_ne_zero _ X_ne_zero
  have small : P.eraseLead.natDegree < 2*(X^m : k[X]).natDegree := by
    rw [natDegree_X_pow,two_mul,←h]
    rcases P.eraseLead_natDegree_lt_or_eraseLead_eq_zero with hl|hz
    · exact hl
    · simpa only [hz,natDegree_zero] using hd
  obtain ⟨w,_,hw⟩ := infinity_square sm small
  have e : c P.eraseLead (X^m)=P := by
    change P.eraseLead+(X^m)^2=P
    rw [←pow_mul,mul_two,←h]
    simpa only [hm.leadingCoeff,C_1,one_mul] using P.eraseLead_add_C_mul_X_pow
  exact ⟨w,by simpa only [e,pow_two] using hw.symm⟩

/-- Infinitely many auxiliary generators meet every local splitting
condition in the common-twist argument. Any nonzero bad-reduction
polynomial may be excluded. -/
theorem local_square_primes [Finite k] {ι : Type*} [Fintype ι]
    (b : ι → Polynomial k) (monic : ∀ i, (b i).Monic) (irr : ∀ i, Irreducible (b i))
    (bad : Polynomial k) (hb : bad≠0) :
    ∃ P : Polynomial k, P.Monic ∧ Irreducible P ∧ ¬P∣bad ∧ Even P.natDegree ∧
      IsSquare (polynomialMap (none : Place k) P) ∧ ∀ i, IsSquare
        (polynomialMap (some (primePlace (irr i)) : Place k) P) := by
  obtain ⟨P,pm,pi,pg,even,aux⟩ := even_split_prime b monic irr bad hb
  refine ⟨P,pm,pi,pg,even,monic_even_square_at_infinity pm pi even,fun i => ?_⟩
  obtain ⟨nd,_,hs⟩ := aux i
  have reverse : ¬b i∣P := fun d => nd (((irr i).associated_of_dvd pi d).symm.dvd)
  exact local_square_of_residue (irr i) reverse hs

end
end Fpt.Rosen
