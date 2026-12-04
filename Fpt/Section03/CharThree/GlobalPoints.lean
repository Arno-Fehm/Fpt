import Fpt.Section03.General.PrimeParameter
import Fpt.Section03.CharThree.Soundness
import Fpt.Section02.RingLanguage

/-! The global point problem in the characteristic-three construction of §3.3.
The implication to Theorem 1.1 uses the actual formula from the manuscript. -/
namespace Fpt.CharThree
noncomputable section
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- Both curves on the same quadratic twist have affine points of nonzero
ordinate. The second equation includes the multiplier from the manuscript. -/
def CommonTwistPoints {K : Type*} [Field K] (c l₁ l₂ : K) : Prop :=
  ∃ d x₁ y₁ x₂ y₂ : K, d ≠ 0 ∧ y₁ ≠ 0 ∧ y₂ ≠ 0 ∧
    d*y₁^2 = quartic l₁ x₁ ∧ d*y₂^2 = c*quartic l₂ x₂

/-- Passing between product witnesses and common-twist witnesses is reversible. -/
theorem formula_iff_commonTwist {K : Type*} [Field K] (b u : K) :
    formula.Holds b u ↔ ∃ s w₁ w₂ : K, frob.Holds u s ∧
      c b s ≠ 0 ∧ lambda (G (c b s)) w₁ ≠ 0 ∧ lambda (G (c b s)) w₂ ≠ 0 ∧
      CommonTwistPoints (c b s) (lambda (G (c b s)) w₁) (lambda (G (c b s)) w₂) := by
  constructor
  · intro h
    obtain ⟨s,w₁,w₂,x,y,z,hs,hn,he⟩ := (formula_iff ..).mp h
    have hc : c b s ≠ 0 := by intro h; simp [h] at hn
    have hz : z ≠ 0 := by intro h; simp [h] at hn
    have h₁ : lambda (G (c b s)) w₁ ≠ 0 := by intro h; simp [h] at hn
    have h₂ : lambda (G (c b s)) w₂ ≠ 0 := by intro h; simp [h] at hn
    let d := quartic (lambda (G (c b s)) w₁) x
    have hp : d*quartic (lambda (G (c b s)) w₂) y = c b s*z^2 := he.symm
    have hd : d ≠ 0 := left_ne_zero_of_mul (hp ▸ mul_ne_zero hc (pow_ne_zero 2 hz))
    refine ⟨s,w₁,w₂,hs,hc,h₁,h₂,d,x,1,y,c b s*z/d,hd,one_ne_zero,
      div_ne_zero (mul_ne_zero hc hz) hd,by simp [d],?_⟩
    field_simp
    linear_combination -hp
  · rintro ⟨s,w₁,w₂,hs,hc,h₁,h₂,d,x₁,y₁,x₂,y₂,hd,hy₁,hy₂,hp₁,hp₂⟩
    exact of_common_twist hs hc h₁ h₂ hd hy₁ hy₂ hp₁ hp₂

/-- The remaining global assertion over the single field 𝔽₃(T) suffices for
all finite constant fields, all parameters, and the places at infinity. -/
theorem isPolePredicate_iff_primeParameter : Fpt.IsPolePredicate 3 2 formula ↔
    ∀ b : Polynomial (ZMod 3), formula.Holds (algebraMap _ (RatFunc (ZMod 3)) b) RatFunc.X := by
  constructor
  · exact fun h => (Fpt.SectionThree.primeParameter_iff formula).mpr h.complete
  · exact fun h => ⟨Nat.prime_two,by decide,sound,(Fpt.SectionThree.primeParameter_iff formula).mp h⟩

/-- The manuscript's proposed Frobenius powers and common twists supply the
native existential definition of the polynomial ring in characteristic three. -/
theorem polynomialRing_of_commonTwists
    (hpoints : ∀ f : Polynomial (ZMod 3),
      let u : RatFunc (ZMod 3) := RatFunc.X
      let b := algebraMap _ (RatFunc (ZMod 3)) f
      ∃ (j : ℕ) (w₁ w₂ : RatFunc (ZMod 3)),
        let a := c b (u^(3^j))
        a ≠ 0 ∧ lambda (G a) w₁ ≠ 0 ∧ lambda (G a) w₂ ≠ 0 ∧
          CommonTwistPoints a (lambda (G a) w₁) (lambda (G a) w₂)) :
    ∃ φ : FirstOrder.Language.ring.Formula (Fin 2), φ.IsExistential ∧
      ∀ (k : Type) [Field k] [Finite k] [CharP k 3] (x u : RatFunc k),
        φ.Realize ![x,u] ↔ InPolyRing x u := by
  apply MathlibLanguage.poleReduction (ℓ := 2) (Φ := formula.toMathlib)
  apply MathlibLanguage.isPolePredicate_toMathlib_iff.mpr
  apply isPolePredicate_iff_primeParameter.mpr
  intro f
  obtain ⟨j,w₁,w₂,h⟩ := hpoints f
  exact (formula_iff_commonTwist ..).mpr ⟨_,w₁,w₂,frob_power _ j,h⟩

end
end Fpt.CharThree
