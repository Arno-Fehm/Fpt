import Fpt.Section03.CharThree.QuarticPairData
import Fpt.Section03.CharThree.NativePrimeEffects
import Fpt.Section03.CharThree.AwayFromNewPrime
import Fpt.Section03.CharThree.NativeTransversality
import Fpt.Section03.CharThree.PairPrimeDescent

/-! The prime required by the common-twist induction, with every local
condition verified for the actual pair of curves and their native Selmer groups. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial Fpt.CompletedPlace
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
variable {k : Type} [Field k] [Finite k] [CharP k 3]
local notation "F" => RatFunc k
local notation "ι" => algebraMap k[X] (RatFunc k)

omit [Finite k] [CharP k 3] in
private theorem poly_ne {f : k[X]} (h : f≠0) : ι f≠0 := by
  exact fun eq => h ((IsFractionRing.injective k[X] F) (eq.trans (map_zero ι).symm))

omit [Finite k] [CharP k 3] in
private theorem reciprocal_avoid {P p : k[X]} (hP : Irreducible P) (hp : Irreducible p)
    (h : ¬p∣P) : ¬P∣p := fun dv => h (hP.associated_of_dvd hp dv).symm.dvd

omit [Finite k] [CharP k 3] in
theorem pairParameter_ne {m d : k[X]} (hm : m≠0) (hd : d≠0) (i : Bool) : pairParameter m d i≠0 := by
  cases i
  · exact poly_ne hd
  · exact mul_ne_zero (poly_ne hd) (poly_ne hm)

omit [Finite k] [CharP k 3] in
theorem pairParameter_ratio {m d : k[X]} (hm : m≠0) (hd : d≠0) (p : k[X]) (i : Bool) :
    pairParameter m (p*d) i / pairParameter m d i=ι p := by
  cases i <;> simp only [pairParameter,pairTwist,Bool.false_eq_true,ite_false,ite_true,map_mul]
  · exact mul_div_cancel_right₀ _ (poly_ne hd)
  · rw [mul_assoc,mul_div_cancel_right₀ _ (mul_ne_zero (poly_ne hd) (poly_ne hm))]

theorem PairSignData.primeChange {a b m P Q d : k[X]} (D : PairSignData a b m P Q)
    (hm : m≠0) (hd : AdmissibleTwist P Q d)
    (h : ∀ j : Bool, MarkedSelmerClass (if j then ι b else ι a) (pairParameter m d j))
    (i : Bool) (c : twistGlobalH (if i then ι b else ι a) (pairParameter m d i))
    (N : NativePrimeEffects (if i then ι b else ι a) (if !i then ι b else ι a)
      (pairParameter m d i) (pairParameter m d (!i))
      (absoluteBranchClass (h i).smooth (h i).twist_ne_zero) c P Q (a*b*m*d) 0) :
    AdmissibleTwist P Q (N.prime*d) ∧
      PrimeChange (s:=pairParameter m (N.prime*d)) h i c (some (primePlace N.irreducible)) := by
  let p := N.prime
  have ha : a≠0 := fun e => D.separated.first_ne (by rw [e,map_zero])
  have hb : b≠0 := fun e => D.separated.second_ne (by rw [e,map_zero])
  have hf : a*b*m*d≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hm) hd.1
  have out : ¬p∣a*b*m*d := fun dv => N.avoid (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv P) Q)
  have np : ¬p∣P := fun dv => N.avoid (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dv _) Q)
  have nq : ¬p∣Q := fun dv => N.avoid (dvd_mul_of_dvd_right dv _)
  have ap := reciprocal_avoid D.irreducibleP N.irreducible np
  have aq := reciprocal_avoid D.irreducibleQ N.irreducible nq
  have good := admissible_mul D.irreducibleP D.irreducibleQ hd N.irreducible.ne_zero ap aq
  have old (R : k[X]) (hR : Irreducible R) (rmon : R.Monic) (rP : R≠P) (rQ : R≠Q) (dvd : R∣a*b*m*d) :
      IsSquare (polynomialMap (some (primePlace hR) : Place k) p) := by
    exact N.old ⟨R,Finset.mem_filter.mpr ⟨(mem_badPrimes hf).mpr ⟨hR,rmon,dvd⟩,rP,rQ⟩⟩ hR
  have ua : ¬p∣a := fun dv => out (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv b) m) d)
  have ub : ¬p∣b := fun dv => out (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dv a) m) d)
  have um : ¬p∣m := fun dv => out (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dv (a*b)) d)
  have ud : ¬p∣d := fun dv => out (dvd_mul_of_dvd_right dv (a*b*m))
  refine ⟨good,⟨pairParameter_ne hm good.1,?_,?_,?_,?_,?_,?_⟩⟩
  · intro j V hV
    cases j
    · have away := unchanged_away_new_prime D.irreducibleP D.irreducibleQ N.irreducible N.monic
          D.firstLocal D.secondLocal ha one_ne_zero hd ap aq N.infinity
          (fun R hR rmon rP rQ dvd => old R hR rmon rP rQ (by
            obtain ⟨z,hz⟩ := dvd
            refine ⟨z*b*m,?_⟩
            calc a*b*m*d=(a*1*d)*b*m := by ring
                 _=(R*z)*b*m := by rw [hz]
                 _=R*(z*b*m) := by ring)) V hV
      let same (t s : F) := ∀ (ht : t≠0) (hs : s≠0),
        pulledKummer (poly_ne ha) ht hs V=twistKummer (ι a) t V
      have fact : same (ι (d*1)) (ι ((p*d)*1)) := fun _ _ => away
      simp only [mul_one] at fact
      exact fact _ _
    · have away := unchanged_away_new_prime D.irreducibleQ D.irreducibleP N.irreducible N.monic
          D.secondLocal D.firstLocal hb hm ⟨hd.1,hd.2.2,hd.2.1⟩ aq ap N.infinity
          (fun R hR rmon rQ rP dvd => old R hR rmon rP rQ (by
            obtain ⟨z,hz⟩ := dvd
            refine ⟨a*z,?_⟩
            calc a*b*m*d=a*(b*m*d) := by ring
                 _=a*(R*z) := by rw [hz]
                 _=R*(a*z) := by ring)) V hV
      let same (t s : F) := ∀ (ht : t≠0) (hs : s≠0),
        pulledKummer (poly_ne hb) ht hs V=twistKummer (ι b) t V
      have fact : same (ι (d*m)) (ι ((p*d)*m)) := fun _ _ => away
      rw [map_mul ι d m,map_mul ι (p*d) m] at fact
      exact fact _ _
  · apply pulledKummer_ramified_of_units
    · rw [pairParameter_ratio hm hd.1]
      exact prime_value_simple N.irreducible dvd_rfl (by
        intro dv
        have hh := Polynomial.natDegree_le_of_dvd dv N.irreducible.ne_zero
        rw [natDegree_pow] at hh
        have hp := N.irreducible.natDegree_pos
        omega)
    · cases i
      · exact val_at_prime_of_not_dvd N.irreducible ua
      · exact val_at_prime_of_not_dvd N.irreducible ub
    · cases i
      · exact val_at_prime_of_not_dvd N.irreducible ud
      · simpa only [pairParameter,pairTwist,ite_true,map_mul] using
          val_at_prime_of_not_dvd N.irreducible (fun dv => (N.irreducible.prime.dvd_mul.mp dv).elim ud um)
  · exact (twistKummer_card _ (h i).smooth (h i).twist_ne_zero).trans N.active
  · exact N.first_zero
  · exact N.second_nonzero
  · exact twistLocalH_subsingleton _ (h (!i)).smooth (h (!i)).twist_ne_zero N.companion

end
end Fpt.CharThree
