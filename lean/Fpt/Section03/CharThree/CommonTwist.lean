import Fpt.Section03.CharThree.GlobalDescent
import Fpt.Section03.CharThree.QuarticPairSelmer
import Fpt.Section03.CharThree.QuarticTwists

/-! The simultaneous Selmer-line criterion in §3.3, over the prime
constant field. All groups and marked classes are those of the
two specific quartics constructed from the polynomial input. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing
variable {k : Type} [Field k] [CharP k 3]

/-- A single twist which gives both marked Selmer lines yields
a single twist with nonzero affine points on both quartics. -/
theorem QuarticPair.commonTwistPoints_of_lines {a w₁ w₂ : k[X]} (pair : QuarticPair a w₁ w₂)
    (d : RatFunc k) (line₁ : MarkedSelmerLine (algebraMap k[X] (RatFunc k) (A (lambda (G a) w₁))) d)
    (line₂ : MarkedSelmerLine (algebraMap k[X] (RatFunc k) (A (lambda (G a) w₂)))
      (d*algebraMap k[X] (RatFunc k) a))
    (sha₁ : FiniteAlternatingSha (algebraMap k[X] (RatFunc k) (A (lambda (G a) w₁))) d)
    (sha₂ : FiniteAlternatingSha (algebraMap k[X] (RatFunc k) (A (lambda (G a) w₂)))
      (d*algebraMap k[X] (RatFunc k) a)) :
    let ι := algebraMap k[X] (RatFunc k)
    CommonTwistPoints (ι a) (ι (lambda (G a) w₁)) (ι (lambda (G a) w₂)) := by
  obtain ⟨P,Q,_,_,hp,hq,_,⟨hdP,hsP⟩,⟨hdQ,hsQ⟩,_,_⟩ := pair.signPrimes
  obtain ⟨x,y,_,hy,ey⟩ := line₁.affinePoint_of_simple_sign hp hdP hsP sha₁
  obtain ⟨z,v,_,hv,ev⟩ := line₂.affinePoint_of_simple_sign hq hdQ hsQ sha₂
  refine ⟨d⁻¹,x,y,z,v,inv_ne_zero line₁.twist_ne_zero,hy,hv,?_,?_⟩
  · rw [ey,←mul_assoc,inv_mul_cancel₀ line₁.twist_ne_zero,one_mul]
    simp only [quartic,A,map_add,map_one,map_pow]
  · rw [ev,←mul_assoc,←mul_assoc,inv_mul_cancel₀ line₁.twist_ne_zero,one_mul]
    simp only [quartic,A,map_add,map_one,map_pow]

/-- The arithmetic conclusion of simultaneous twisting, stated on the
two actual Selmer groups over k(T) with their prescribed branch classes. -/
def CommonSelmerLines (k : Type) [Field k] [CharP k 3] : Prop :=
  ∀ a w₁ w₂ : k[X], QuarticPair a w₁ w₂ →
    let ι := algebraMap k[X] (RatFunc k)
    ∃ d : RatFunc k, MarkedSelmerLine (ι (A (lambda (G a) w₁))) d ∧
      MarkedSelmerLine (ι (A (lambda (G a) w₂))) (d*ι a)

/-- It suffices to perform the simultaneous twist over 𝔽₃(T) and verify
finiteness and alternating duality there. -/
theorem isPolePredicate_of_selmer_lines (surgery : CommonSelmerLines (ZMod 3))
    (duality : ∀ a t : RatFunc (ZMod 3), a≠0 → t≠0 → FiniteAlternatingSha a t) :
    Fpt.IsPolePredicate 3 2 formula := by
  apply isPolePredicate_of_quartic_pair_points
  intro a w₁ w₂ pair
  obtain ⟨d,h₁,h₂⟩ := surgery _ _ _ pair
  exact pair.commonTwistPoints_of_lines d h₁ h₂
    (duality _ _ h₁.smooth h₁.twist_ne_zero) (duality _ _ h₂.smooth h₂.twist_ne_zero)

/-- The same two arithmetic assertions imply the mathematical-language
statement of Theorem 1.1 in characteristic three. -/
theorem polynomialRing_of_selmer_lines (surgery : CommonSelmerLines (ZMod 3))
    (duality : ∀ a t : RatFunc (ZMod 3), a≠0 → t≠0 → FiniteAlternatingSha a t) :
    ∃ φ : FirstOrder.Language.ring.Formula (Fin 2), φ.IsExistential ∧
      ∀ (k : Type) [Field k] [Finite k] [CharP k 3] (x u : RatFunc k),
        φ.Realize ![x,u] ↔ InPolyRing x u := by
  apply MathlibLanguage.poleReduction (ℓ := 2) (Φ := formula.toMathlib)
  exact MathlibLanguage.isPolePredicate_toMathlib_iff.mpr (isPolePredicate_of_selmer_lines surgery duality)

end
end Fpt.CharThree
