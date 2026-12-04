import Fpt.Section03.CharThree.PrimeLocalConditions
import Fpt.Section03.CharThree.TwistAdmissibility

/-! All unchanged local conditions in a common-twist step, using
the old bad primes, the two distinguished primes and good reduction. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial Fpt.CompletedPlace
attribute [local instance] Classical.decEq
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
variable {k : Type} [Field k] [Finite k] [CharP k 3]
local notation "F" => RatFunc k
local notation "ι" => algebraMap k[X] (RatFunc k)

omit [Finite k] [CharP k 3] in
theorem twist_ratio_polynomial (P : Place k) {d m : k[X]} (hd : d≠0) (hm : m≠0) (p : k[X]) :
    inclusion P (ι ((p*d)*m))/inclusion P (ι (d*m))=polynomialMap P p := by
  have hn : inclusion P (ι (d*m))≠0 := (_root_.map_ne_zero (inclusion P)).2
    (RatFunc.algebraMap_ne_zero (mul_ne_zero hd hm))
  change inclusion P (ι ((p*d)*m))/inclusion P (ι (d*m))=inclusion P (ι p)
  rw [mul_assoc p d m,map_mul ι p (d*m),map_mul (inclusion P),mul_div_cancel_right₀ _ hn]

theorem unchanged_away_new_prime {a b m n P Q d p : k[X]}
    (hP : Irreducible P) (hQ : Irreducible Q) (hp : Irreducible p) (pm : p.Monic)
    (own : SignPlaceConditions (primePlace hP) a b n)
    (companion : SignPlaceConditions (primePlace hQ) b a m)
    (ha : a≠0) (hm : m≠0) (hd : AdmissibleTwist P Q d)
    (_avoidP : ¬P∣p) (avoidQ : ¬Q∣p)
    (sqInf : IsSquare (polynomialMap (none : Place k) p))
    (old : ∀ (R : k[X]) (hR : Irreducible R), R.Monic → R≠P → R≠Q → R∣a*m*d →
      IsSquare (polynomialMap (some (primePlace hR) : Place k) p)) :
    ∀ V≠some (primePlace hp),
      pulledKummer (RatFunc.algebraMap_ne_zero ha)
        (RatFunc.algebraMap_ne_zero (mul_ne_zero hd.1 hm))
        (RatFunc.algebraMap_ne_zero (mul_ne_zero (mul_ne_zero hp.ne_zero hd.1) hm)) V=
      twistKummer (ι a) (ι (d*m)) V := by
  have hA := RatFunc.algebraMap_ne_zero ha
  have ht := RatFunc.algebraMap_ne_zero (mul_ne_zero hd.1 hm)
  have hs := RatFunc.algebraMap_ne_zero (mul_ne_zero (mul_ne_zero hp.ne_zero hd.1) hm)
  intro V hV
  cases V with
  | none =>
    apply pulledKummer_of_square hA ht hs
    rwa [twist_ratio_polynomial _ hd.1 hm p]
  | some ν =>
    obtain ⟨R,hR,rmon,rfl⟩ := monic_prime_representative ν
    by_cases rP : R=P
    · subst R
      exact own.pulledKummer_own hA ht hs
    by_cases rQ : R=Q
    · subst R
      have hc := companion.pulledKummer_companion
        hA (RatFunc.algebraMap_ne_zero hm)
        (RatFunc.algebraMap_ne_zero hd.1) (RatFunc.algebraMap_ne_zero (mul_ne_zero hp.ne_zero hd.1))
        (val_at_prime_of_not_dvd hQ hd.2.2)
        (val_at_prime_of_not_dvd hQ (fun h => (hQ.prime.dvd_mul.mp h).elim avoidQ hd.2.2))
      let same (t s : F) := ∀ (ht : t≠0) (hs : s≠0),
        pulledKummer hA ht hs (some (primePlace hQ))=twistKummer (ι a) t (some (primePlace hQ))
      have fact : same (ι (d*m)) (ι ((p*d)*m)) := by
        rw [map_mul ι d m,map_mul ι (p*d) m]
        exact fun _ _ => hc
      exact fact ht hs
    by_cases bad : R∣a*m*d
    · apply pulledKummer_of_square hA ht hs
      rw [twist_ratio_polynomial _ hd.1 hm p]
      exact old R hR rmon rP rQ bad
    have rp : ¬R∣p := by
      intro h
      have eq := eq_of_monic_of_associated rmon pm (hR.associated_of_dvd hp h)
      subst R
      exact hV rfl
    have ra : ¬R∣a := fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h m) d)
    have rm : ¬R∣m := fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h a) d)
    have rd : ¬R∣d := fun h => bad (dvd_mul_of_dvd_right h (a*m))
    apply pulledKummer_of_units (primePlace hR) hA ht hs
    · exact val_at_prime_of_not_dvd hR ra
    · exact val_at_prime_of_not_dvd hR (fun h => (hR.prime.dvd_mul.mp h).elim rd rm)
    · exact val_at_prime_of_not_dvd hR (fun h => (hR.prime.dvd_mul.mp h).elim
        (fun z => (hR.prime.dvd_mul.mp z).elim rp rd) rm)

end
end Fpt.CharThree
