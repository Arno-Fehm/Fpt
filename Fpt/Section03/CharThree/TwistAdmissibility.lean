import Fpt.Section03.General.FiniteBadPlaces
import Fpt.Section03.CharThree.QuarticPairSigns

/-! The finite exceptional set and the conditions retained at the
two distinguished primes during repeated common quadratic twists. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial Fpt.CompletedPlace
attribute [local instance] Classical.decEq
variable {k : Type} [Field k]

def AdmissibleTwist (P Q d : k[X]) : Prop := d≠0 ∧ ¬P∣d ∧ ¬Q∣d

theorem admissible_one {P Q : k[X]} (hP : Irreducible P) (hQ : Irreducible Q) :
    AdmissibleTwist P Q 1 := ⟨one_ne_zero,fun h => hP.not_isUnit (isUnit_of_dvd_one h),
      fun h => hQ.not_isUnit (isUnit_of_dvd_one h)⟩

theorem admissible_mul {P Q d p : k[X]} (hP : Irreducible P) (hQ : Irreducible Q)
    (hd : AdmissibleTwist P Q d) (hp : p≠0) (avoidP : ¬P∣p) (avoidQ : ¬Q∣p) :
    AdmissibleTwist P Q (p*d) :=
  ⟨mul_ne_zero hp hd.1,fun h => (hP.prime.dvd_mul.mp h).elim avoidP hd.2.1,
    fun h => (hQ.prime.dvd_mul.mp h).elim avoidQ hd.2.2⟩

def oldBadPrimes (f P Q : k[X]) : Finset k[X] := (badPrimes f).filter (fun R => R≠P ∧ R≠Q)

theorem oldBadPrimes_spec {f P Q : k[X]} (hf : f≠0) (i : oldBadPrimes f P Q) :
    Irreducible i.val ∧ i.val.Monic ∧ i.val∣f ∧ i.val≠P ∧ i.val≠Q := by
  obtain ⟨mem,hP,hQ⟩ := Finset.mem_filter.mp i.property
  obtain ⟨irr,mon,dv⟩ := (mem_badPrimes hf).mp mem
  exact ⟨irr,mon,dv,hP,hQ⟩

theorem oldBadPrimes_unit {f P Q : k[X]} (hf : f≠0) (hP : Irreducible P) (hQ : Irreducible Q)
    (mP : P.Monic) (mQ : Q.Monic) (i : oldBadPrimes f P Q) : ¬P∣i.val ∧ ¬Q∣i.val := by
  obtain ⟨irr,mon,_,neP,neQ⟩ := oldBadPrimes_spec hf i
  exact ⟨fun h => neP (eq_of_monic_of_associated mon mP
    (hP.associated_of_dvd irr h).symm),
    fun h => neQ (eq_of_monic_of_associated mon mQ
      (hQ.associated_of_dvd irr h).symm)⟩

/-- Every finite place outside the signs and the old bad list is good
for both short equations, since their polynomial coefficients are units. -/
theorem no_factor_outside_old {f P Q R : k[X]} (hf : f≠0) (hi : Irreducible R) (hm : R.Monic)
    (hP : R≠P) (hQ : R≠Q) (outside : R∉oldBadPrimes f P Q) : ¬R∣f := by
  intro hd
  apply outside
  exact Finset.mem_filter.mpr ⟨(mem_badPrimes hf).mpr ⟨hi,hm,hd⟩,hP,hQ⟩

theorem oldBadPrimes_covers {f P Q R : k[X]} (hf : f≠0) (hi : Irreducible R) (hm : R.Monic)
    (hd : R∣f) : R=P ∨ R=Q ∨ ∃ i : oldBadPrimes f P Q, i.val=R := by
  by_cases hP : R=P
  · exact Or.inl hP
  by_cases hQ : R=Q
  · exact Or.inr (Or.inl hQ)
  exact Or.inr (Or.inr ⟨⟨R,Finset.mem_filter.mpr ⟨(mem_badPrimes hf).mpr ⟨hi,hm,hd⟩,hP,hQ⟩⟩,rfl⟩)

end
end Fpt.CharThree
