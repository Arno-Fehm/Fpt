import Fpt.Section03.CharThree.GlobalPoints
import Fpt.Section03.CharThree.LocalPoints
import Fpt.Section03.CharThree.Specialization
import Fpt.Section03.CharThree.SignSubfields
import Fpt.Section03.CharThree.TwoTorsion
import Fpt.Section03.CharThree.WildCubic
import Fpt.Section03.CharThree.ArithmeticCohomology
import Fpt.Section03.CharThree.TorsionAction
import Fpt.Section03.CharThree.SignPlaces
import Fpt.Section03.CharThree.LocalQuotient
import Fpt.Section03.CharThree.SelmerLine
import Fpt.Section03.CharThree.QuarticDescent
import Fpt.Section03.CharThree.QuarticLocalisation

/-! The local and Galois inputs to the final proposition of §3.3. For every
polynomial input a single pair simultaneously has all the properties below. -/
namespace Fpt.CharThree
open Polynomial Fpt.CompletedPlace
noncomputable section
variable {k : Type} [Field k]

/-- The two quartics over k(T), with their simple sign primes, splitting groups,
and separate local points in every completion. -/
structure QuarticPair (a w₁ w₂ : k[X]) : Prop where
  multiplier : a ≠ 0
  parameters : lambda (G a) w₁ ≠ 0 ∧ lambda (G a) w₂ ≠ 0
  signPrimes : ∃ P Q : k[X], P.Monic ∧ Q.Monic ∧ Irreducible P ∧ Irreducible Q ∧ P≠Q ∧
    (P ∣ A (lambda (G a) w₁) ∧ ¬ P^2 ∣ A (lambda (G a) w₁)) ∧
    (Q ∣ A (lambda (G a) w₂) ∧ ¬ Q^2 ∣ A (lambda (G a) w₂)) ∧
    ¬ P ∣ a*(G a)*lambda (G a) w₂*A (lambda (G a) w₂) ∧
    ¬ Q ∣ a*(G a)*lambda (G a) w₁*A (lambda (G a) w₁)
  firstAction : FullRootAction (reciprocalPolynomial (algebraMap k[X] (RatFunc k) (A (lambda (G a) w₁))))
  secondAction : FullRootAction (reciprocalPolynomial (algebraMap k[X] (RatFunc k) (A (lambda (G a) w₂))))
  signs_independent : ¬ IsSquare (algebraMap k[X] (RatFunc k) (A (lambda (G a) w₁)*A (lambda (G a) w₂)))
  localPoints : ∀ P : Place k,
    NonzeroAffinePoint 1 (polynomialMap P (lambda (G a) w₁)) ∧
    NonzeroAffinePoint (polynomialMap P a) (polynomialMap P (lambda (G a) w₂))

/-- The two distinct finite places in the same pair realize all of the
local cohomology and companion good-reduction assertions of §3.3. -/
theorem QuarticPair.distinguishedPlaces [Finite k] [CharP k 3] {a w₁ w₂ : k[X]}
    (pair : QuarticPair a w₁ w₂) :
    ∃ ν μ : FinitePlace k, ν≠μ ∧
      SignPlaceConditions ν (A (lambda (G a) w₁)) (A (lambda (G a) w₂)) a ∧
      SignPlaceConditions μ (A (lambda (G a) w₂)) (A (lambda (G a) w₁)) 1 := by
  obtain ⟨P,Q,hmP,hmQ,hP,hQ,hne,⟨hdP,hsP⟩,⟨hdQ,hsQ⟩,h₁,h₂⟩ := pair.signPrimes
  refine ⟨primePlace hP,primePlace hQ,?_,?_,?_⟩
  · intro e
    have he : Ideal.span {P}=Ideal.span {Q} := congrArg (fun ν : FinitePlace k => ν.asIdeal) e
    exact hne (eq_of_monic_of_associated hmP hmQ (Ideal.span_singleton_eq_span_singleton.mp he))
  · apply signPlaceConditions_of_simple hP hdP hsP
    · exact fun h => h₁ (dvd_mul_of_dvd_right h _)
    · exact fun h => h₁ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _)
  · apply signPlaceConditions_of_simple hQ hdQ hsQ
    · exact fun h => h₂ (dvd_mul_of_dvd_right h _)
    · exact fun h => hQ.not_isUnit (isUnit_of_dvd_one h)

theorem exists_quartic_pair [Finite k] [CharP k 3] {u : k[X]} (hu : 0 < u.natDegree) (b : k[X]) :
    ∃ (j : ℕ) (w₁ w₂ : k[X]), QuarticPair (c b (u^(3^j))) w₁ w₂ := by
  obtain ⟨j,ha,hg,hloc⟩ := everywhere_locally_soluble hu b
  let a := c b (u^(3^j))
  change 0 < a.natDegree at ha
  change 0 < (G a).natDegree at hg
  have ha0 : a≠0 := by rintro h; simp [h] at ha
  have hg0 : G a≠0 := by rintro h; simp [h] at hg
  have hab : A (G a) ≠ 0 := by
    have hnat : (A (G a)).natDegree = 2*(G a).natDegree := by
      rw [A,natDegree_add_eq_right_of_natDegree_lt (by simp [natDegree_pow]; omega),natDegree_pow]
    intro h; simp only [h,natDegree_zero] at hnat; omega
  obtain ⟨w₁,w₂,P,Q,hmP,hmQ,hP,hQ,hpq,h₁,h₂,h₃,h₄⟩ := exists_two_sign_primes (G a) a hg0 ha0 hab
  have hpos (r l : k[X]) (hr : Irreducible r) (hrl : r ∣ A l) : l≠0 := by
    intro h
    apply hr.not_isUnit
    exact isUnit_of_dvd_one (by simpa [A,h] using hrl)
  exact ⟨j,w₁,w₂,ha0,⟨hpos _ _ hP h₁.1,hpos _ _ hQ h₂.1⟩,
    ⟨P,Q,hmP,hmQ,hP,hQ,hpq,h₁,h₂,h₃,h₄⟩,
    full_quartic_at_sign_prime hP (PerfectField.separable_of_irreducible hP) h₁.1 h₁.2,
    full_quartic_at_sign_prime hQ (PerfectField.separable_of_irreducible hQ) h₂.1 h₂.2,
    nonsquare_product_at_simple_prime hP h₁.1 h₁.2 (fun h => h₃ (dvd_mul_of_dvd_right h _)),hloc w₁ w₂⟩

/-- A common global twist for the locally soluble pairs implies the
pole-predicate assertion, including its uniformity in the constant field. -/
theorem isPolePredicate_of_quartic_pair_points
    (global : ∀ (a w₁ w₂ : (ZMod 3)[X]), QuarticPair a w₁ w₂ →
      let ι := algebraMap (ZMod 3)[X] (RatFunc (ZMod 3))
      CommonTwistPoints (ι a) (ι (lambda (G a) w₁)) (ι (lambda (G a) w₂))) :
    Fpt.IsPolePredicate 3 2 formula := by
  apply isPolePredicate_iff_primeParameter.mpr
  intro f
  obtain ⟨j,w₁,w₂,hpair⟩ := exists_quartic_pair (u:=X) (by simp) f
  let ι := algebraMap (ZMod 3)[X] (RatFunc (ZMod 3))
  let a := c f (X^(3^j))
  have he : ι X = RatFunc.X := rfl
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  have hpoints : CommonTwistPoints (ι a) (ι (lambda (G a) w₁)) (ι (lambda (G a) w₂)) :=
    global _ _ _ hpair
  apply (formula_iff_commonTwist ..).mpr
  refine ⟨_,ι w₁,ι w₂,frob_power _ j,?_⟩
  have ht := And.intro (hinj.ne hpair.multiplier) (And.intro (hinj.ne hpair.parameters.1)
    (And.intro (hinj.ne hpair.parameters.2) hpoints))
  simpa only [a,map_zero,c,G,lambda,map_add,map_mul,map_sub,map_pow,he] using ht

end
end Fpt.CharThree
