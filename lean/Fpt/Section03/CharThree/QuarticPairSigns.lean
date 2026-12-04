import Fpt.Section03.CharThree.AbsoluteSigns
import Fpt.Section03.CharThree.PolePredicate
import Fpt.Section03.General.Multiquadratic

/-! The two actual cubic sign fields remain independent of each other and
of the auxiliary field obtained by taking radicals of units at both selected
places. The two sign patterns occur on automorphisms fixing every auxiliary
radical, including those from the constant field. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial Fpt.CompletedPlace Fpt.Multiquadratic
attribute [local instance] Classical.decEq

variable {F : Type} [Field F]

private theorem nonsquare_of_value {v : Valuation F Γ} {x : F} (hx : v x=WithZero.exp (-1:ℤ)) :
    ¬IsSquare x := by
  rintro ⟨y,rfl⟩
  rw [←pow_two,map_pow] at hx
  have hy : v y≠0 := by
    intro h
    rw [h,zero_pow (by decide : 2≠0)] at hx
    exact WithZero.exp_ne_zero hx.symm
  rw [← WithZero.exp_log hy,← WithZero.exp_nsmul,WithZero.exp_inj,nsmul_eq_mul] at hx
  omega

/-- The two simple sign coefficients and the actual S₃ actions. -/
structure SeparatedCubicParameters (a b : F) (v w : Valuation F Γ) : Prop where
  first : v a=WithZero.exp (-1:ℤ)
  first_unit : w a=1
  second : w b=WithZero.exp (-1:ℤ)
  second_unit : v b=1
  first_full : FullRootAction (cubicResolvent a)
  second_full : FullRootAction (cubicResolvent b)

def auxiliaryUnits (v w : Valuation F Γ) : Submonoid F where
  carrier := {x | v x=1 ∧ w x=1}
  one_mem' := ⟨map_one _,map_one _⟩
  mul_mem' x y := ⟨by rw [map_mul,x.1,y.1,one_mul],by rw [map_mul,x.2,y.2,one_mul]⟩

variable [CharP F 3] {a b : F} {v w : Valuation F Γ}

omit [CharP F 3] in
theorem SeparatedCubicParameters.first_ne (D : SeparatedCubicParameters a b v w) : a≠0 :=
  fun e => WithZero.exp_ne_zero (D.first.symm.trans (by rw [e,map_zero]))

omit [CharP F 3] in
theorem SeparatedCubicParameters.second_ne (D : SeparatedCubicParameters a b v w) : b≠0 :=
  fun e => WithZero.exp_ne_zero (D.second.symm.trans (by rw [e,map_zero]))

/-- The required sign table in the precise three-point permutation actions
of the two elliptic two-torsion modules, for arbitrary nonzero twists. -/
theorem SeparatedCubicParameters.mixedSigns (D : SeparatedCubicParameters a b v w) {t s : F}
    (ht : t≠0) (hs : s≠0) (l : List (F×SeparableClosure F))
    (rad : ∀ z∈l, v z.1=1 ∧ w z.1=1 ∧ z.2^2=algebraMap F (SeparableClosure F) z.1) :
    let p := threePointAbsoluteSign D.first_ne ht D.first_full
    let q := threePointAbsoluteSign D.second_ne hs D.second_full
    ∃ σ∈stabilizer l, ∃ τ∈stabilizer l, p σ= -1 ∧ q σ=1 ∧ p τ=1 ∧ q τ= -1 := by
  obtain ⟨α,hα,hp⟩ := threePointAbsoluteSign_fixes_sqrt D.first_ne ht (nonsquare_of_value D.first) D.first_full
  obtain ⟨β,hβ,hq⟩ := threePointAbsoluteSign_fixes_sqrt D.second_ne hs (nonsquare_of_value D.second) D.second_full
  apply mixed_signs_fixing_radicals (auxiliaryUnits v w) l (fun z h => ⟨⟨(rad z h).1,(rad z h).2.1⟩,(rad z h).2.2⟩)
    hα hβ _ _ hp hq
  · intro d hd
    exact nonsquare_of_value (v:=v) (by rw [map_mul,D.first,hd.1,mul_one])
  · intro d hd
    exact nonsquare_of_value (v:=w) (by rw [map_mul,D.second,hd.2,mul_one])
  · intro d hd
    exact nonsquare_of_value (v:=v) (by rw [map_mul,map_mul,D.first,D.second_unit,hd.1,mul_one,mul_one])

section Curve
variable {k : Type} [Field k] [CharP k 3]

omit [CharP k 3] in
theorem prime_value_one {P f : k[X]} (hP : Irreducible P) (hf : ¬P∣f) :
    (primePlace hP).valuation (RatFunc k) (algebraMap k[X] (RatFunc k) f)=1 := by
  rw [(primePlace hP).valuation_of_algebraMap]
  apply (primePlace hP).intValuation_eq_one_iff.mpr
  change f∉Ideal.span {P}
  simpa only [Ideal.mem_span_singleton] using hf

omit [CharP k 3] in
theorem prime_value_simple {P f : k[X]} (hP : Irreducible P) (hd : P∣f) (hs : ¬P^2∣f) :
    (primePlace hP).valuation (RatFunc k) (algebraMap k[X] (RatFunc k) f)=WithZero.exp (-1:ℤ) := by
  have h := value_of_simple_prime hP hd hs
  change Valued.v (inclusion (some (primePlace hP)) (algebraMap k[X] (RatFunc k) f))=_ at h
  rw [value_inclusion] at h
  exact h

/-- Both sign primes and both separated S₃ actions are available for the
same original pair, independently of its subsequent twists. -/
theorem QuarticPair.separatedCubicParameters {m x y : k[X]} (pair : QuarticPair m x y) :
    let i := algebraMap k[X] (RatFunc k)
    ∃ P Q : k[X], ∃ hP : Irreducible P, ∃ hQ : Irreducible Q, P.Monic ∧ Q.Monic ∧ P≠Q ∧
      SeparatedCubicParameters (i (A (lambda (G m) x))) (i (A (lambda (G m) y)))
        ((primePlace hP).valuation (RatFunc k)) ((primePlace hQ).valuation (RatFunc k)) := by
  obtain ⟨P,Q,pm,qm,hP,hQ,ne,⟨pd,ps⟩,⟨qd,qs⟩,h₁,h₂⟩ := pair.signPrimes
  have ffull (P l : k[X]) (hi : Irreducible P) (hd : P∣A l) (hs : ¬P^2∣A l) :
      FullRootAction (cubicResolvent (algebraMap k[X] (RatFunc k) (A l))) := by
    have hn := nonsquare_at_simple_prime hi hd hs
    have nz : algebraMap k[X] (RatFunc k) (A l)≠0 := fun e => hn (by simp [e])
    exact full_cubic_at_nonsquare nz hn (resolvent_irreducible hi hd hs)
  exact ⟨P,Q,hP,hQ,pm,qm,ne,prime_value_simple hP pd ps,
    prime_value_one hQ (fun h => h₂ (dvd_mul_of_dvd_right h _)),prime_value_simple hQ qd qs,
    prime_value_one hP (fun h => h₁ (dvd_mul_of_dvd_right h _)),ffull _ _ hP pd ps,ffull _ _ hQ qd qs⟩

omit [CharP k 3] in
/-- Polynomials avoiding the two sign primes are simultaneous units there.
This includes the generators of all other finite places. -/
theorem polynomial_auxiliary_unit {P Q f : k[X]} (hP : Irreducible P) (hQ : Irreducible Q)
    (hp : ¬P∣f) (hq : ¬Q∣f) :
    algebraMap k[X] (RatFunc k) f ∈ auxiliaryUnits ((primePlace hP).valuation (RatFunc k))
      ((primePlace hQ).valuation (RatFunc k)) :=
  ⟨prime_value_one hP hp,prime_value_one hQ hq⟩

omit [CharP k 3] in
/-- A nonzero constant, in particular the radicand for the quadratic
constant extension, is an auxiliary unit at every finite sign prime. -/
theorem constant_auxiliary_unit {P Q : k[X]} (hP : Irreducible P) (hQ : Irreducible Q)
    {c : k} (hc : c≠0) :
    algebraMap k[X] (RatFunc k) (C c) ∈ auxiliaryUnits ((primePlace hP).valuation (RatFunc k))
      ((primePlace hQ).valuation (RatFunc k)) := by
  have hu : IsUnit (C c) := (isUnit_iff_ne_zero.mpr hc).map C
  exact polynomial_auxiliary_unit hP hQ (fun h => hP.not_isUnit (isUnit_of_dvd_unit h hu))
    (fun h => hQ.not_isUnit (isUnit_of_dvd_unit h hu))

end Curve
end
end Fpt.CharThree
