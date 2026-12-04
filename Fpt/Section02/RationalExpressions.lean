import Fpt.Section02.ConstantGenerator
import Fpt.Section01.FiniteDescent

/-! Simultaneous substitution in the rational expressions of Lemma 2.29.
Denominator nonvanishing is part of the definition. -/
namespace Fpt
open Polynomial
open scoped nonZeroDivisors
noncomputable section

variable {p : ℕ} [Fact p.Prime] {k L : Type} [Field k] [Field L]

/-- Evaluate the transcendental variable at a nonconstant u after applying
one coefficient embedding i. The same map acts on every expression and witness. -/
def substituteRational (i : L →+* k) (u : RatFunc k) (hu : ¬IsConstant u) :
    RatFunc L →+* RatFunc k :=
  RatFunc.liftRingHom ((aeval u).toRingHom.comp (mapRingHom i)) (by
    intro f hf
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    have hh := transcendental_iff_injective.mp (transcendental_of_nonconstant hu)
    exact fun h => (mem_nonZeroDivisors_iff_ne_zero.mp hf)
      ((Polynomial.map_eq_zero_iff i.injective).mp ((map_eq_zero_iff _ hh).mp h)))

@[simp] theorem substituteRational_poly (i : L →+* k) (u : RatFunc k) (hu : ¬IsConstant u) (f : L[X]) :
    substituteRational i u hu (algebraMap L[X] (RatFunc L) f) = aeval u (f.map i) := by
  simp [substituteRational]

@[simp] theorem substituteRational_X (i : L →+* k) (u : RatFunc k) (hu : ¬IsConstant u) :
    substituteRational i u hu RatFunc.X = u := by
  rw [← RatFunc.algebraMap_X,substituteRational_poly,Polynomial.map_X,aeval_X]

@[simp] theorem substituteRational_C (i : L →+* k) (u : RatFunc k) (hu : ¬IsConstant u) (c : L) :
    substituteRational i u hu (RatFunc.C c) = RatFunc.C (i c) := by
  rw [← RatFunc.algebraMap_C,substituteRational_poly,Polynomial.map_C,aeval_C]
  rfl

theorem asEquivalent.map {R S : Type*} [CommRing R] [CommRing S] {p : ℕ}
    (i : R →+* S) {a b : R} (h : asEquivalent p a b) : asEquivalent p (i a) (i b) := by
  obtain ⟨w,hw⟩ := h
  exact ⟨i w, by simpa using congrArg i hw⟩

/-- A quotient of polynomials in Y with coefficients that are polynomials in T. -/
structure RationalExpression (p : ℕ) where
  num : Polynomial (Polynomial (ZMod p))
  denom : Polynomial (Polynomial (ZMod p))

namespace RationalExpression
section Polynomial
variable {R : Type*} [CommRing R] [CharP R p]
def valuePoly (a : Polynomial (Polynomial (ZMod p))) (u y : R) := a.eval₂ (primeEval u) y

theorem map_valuePoly {S : Type*} [CommRing S] [CharP S p] (i : R →+* S)
    (a : Polynomial (Polynomial (ZMod p))) (u y : R) :
    i (valuePoly a u y) = valuePoly a (i u) (i y) := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => simpa [valuePoly,eval₂_add] using congrArg₂ (·+·) ha hb
  | monomial n c => simp [valuePoly,eval₂_monomial,map_primeEval]

end Polynomial
variable {R : Type*} [Field R] [CharP R p]
def Defined (r : RationalExpression p) (u y : R) := valuePoly r.denom u y ≠ 0
def value (r : RationalExpression p) (u y : R) := valuePoly r.num u y / valuePoly r.denom u y

theorem map_value {S : Type*} [Field S] [CharP S p] (i : R →+* S)
    (r : RationalExpression p) (u y : R) : i (r.value u y) = r.value (i u) (i y) := by
  simp [value,map_valuePoly]

theorem defined_map_iff {S : Type*} [Field S] [CharP S p] (i : R →+* S)
    (r : RationalExpression p) (u y : R) : r.Defined (i u) (i y) ↔ r.Defined u y := by
  rw [Defined,← map_valuePoly,map_ne_zero_iff _ i.injective,Defined]

end RationalExpression

/-- Injectivity of specialization also transports denominator-definedness. -/
theorem substitute_expression [CharP L p] [CharP k p] (i : L →+* k)
    {u : RatFunc k} (hu : ¬IsConstant u) (P : Polynomial L) (r : RationalExpression p) :
    let v := algebraMap L[X] (RatFunc L) P
    (r.Defined u (aeval u (P.map i)) ↔ r.Defined RatFunc.X v) ∧
    substituteRational i u hu (r.value RatFunc.X v) = r.value u (aeval u (P.map i)) := by
  dsimp only
  let e := substituteRational i u hu
  exact ⟨by simpa [e] using r.defined_map_iff e (RatFunc.X : RatFunc L) (algebraMap L[X] (RatFunc L) P),
    by simpa [e] using r.map_value e (RatFunc.X : RatFunc L) (algebraMap L[X] (RatFunc L) P)⟩

end
end Fpt
