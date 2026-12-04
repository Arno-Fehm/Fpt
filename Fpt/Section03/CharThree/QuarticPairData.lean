import Fpt.Section03.CharThree.QuarticPairSigns

/-! A single choice of the two sign primes carries both the Galois
separation and the local cohomology conditions used at every twist. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial Fpt.CompletedPlace
variable {k : Type} [Field k] [Finite k] [CharP k 3]
local notation "F" => RatFunc k
local notation "ι" => algebraMap k[X] (RatFunc k)

structure PairSignData (a b m P Q : k[X]) : Prop where
  monicP : P.Monic
  monicQ : Q.Monic
  irreducibleP : Irreducible P
  irreducibleQ : Irreducible Q
  different : P≠Q
  separated : SeparatedCubicParameters (ι a) (ι b)
    ((primePlace irreducibleP).valuation F) ((primePlace irreducibleQ).valuation F)
  firstLocal : SignPlaceConditions (primePlace irreducibleP) a b m
  secondLocal : SignPlaceConditions (primePlace irreducibleQ) b a 1

theorem QuarticPair.signData {m w₁ w₂ : k[X]} (pair : QuarticPair m w₁ w₂) :
    ∃ P Q : k[X], PairSignData (A (lambda (G m) w₁)) (A (lambda (G m) w₂)) m P Q := by
  obtain ⟨P,Q,pm,qm,hP,hQ,ne,⟨pd,ps⟩,⟨qd,qs⟩,h₁,h₂⟩ := pair.signPrimes
  have pb : ¬P∣A (lambda (G m) w₂) := fun h => h₁ (dvd_mul_of_dvd_right h _)
  have qa : ¬Q∣A (lambda (G m) w₁) := fun h => h₂ (dvd_mul_of_dvd_right h _)
  have pM : ¬P∣m := fun h => h₁ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _)
  have full (R l : k[X]) (ir : Irreducible R) (dv : R∣A l) (simple : ¬R^2∣A l) :
      FullRootAction (cubicResolvent (ι (A l))) := by
    have ns := nonsquare_at_simple_prime ir dv simple
    have nz : ι (A l)≠0 := fun eq => ns (by simp [eq])
    exact full_cubic_at_nonsquare nz ns (resolvent_irreducible ir dv simple)
  refine ⟨P,Q,pm,qm,hP,hQ,ne,?_,?_,?_⟩
  · exact ⟨prime_value_simple hP pd ps,prime_value_one hQ qa,prime_value_simple hQ qd qs,
      prime_value_one hP pb,full _ _ hP pd ps,full _ _ hQ qd qs⟩
  · exact signPlaceConditions_of_simple hP pd ps pb pM
  · exact signPlaceConditions_of_simple hQ qd qs qa (fun h => hQ.not_isUnit (isUnit_of_dvd_one h))

end
end Fpt.CharThree
