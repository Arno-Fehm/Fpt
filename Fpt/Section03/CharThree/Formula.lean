import Fpt.Section02.Frobenius

/-! Section 3, characteristic three. The six witnesses and both quartics
in the pole predicate are written in the pure ring language. -/

namespace Fpt.CharThree
open MvPolynomial
noncomputable section

variable {R : Type*} [CommRing R]

def c (b s : R) : R := b+s^2
def G (a : R) : R := a^9-a
def lambda (a w : R) : R := a+a^3*w^4
def A (l : R) : R := 1+l^2
def quartic (l x : R) : R := A l*x^4+x+1

/-- Daans's parameter-free symmetric Frobenius formula for genus zero. -/
def frob : BinaryFormula := symFrobFormula 3 27

theorem frob_power {K : Type*} [Field K] [CharP K 3] (u : K) (j : ℕ) :
    frob.Holds u (u^(3^j)) :=
  (symFrobFormula_realize ..).mpr ((show FrobOrbit 3 u (u^(3^j)) from ⟨j,rfl⟩).asTests 27)

/-- The six variables are s, w₁, w₂, X, Y, z, in that order. -/
def formula : BinaryFormula :=
  let b : Term (Fin 2 ⊕ Fin 6) := X (.inl 0)
  let u : Term (Fin 2 ⊕ Fin 6) := X (.inl 1)
  let s : Term (Fin 2 ⊕ Fin 6) := X (.inr 0)
  let w₁ : Term (Fin 2 ⊕ Fin 6) := X (.inr 1)
  let w₂ : Term (Fin 2 ⊕ Fin 6) := X (.inr 2)
  let x : Term (Fin 2 ⊕ Fin 6) := X (.inr 3)
  let y : Term (Fin 2 ⊕ Fin 6) := X (.inr 4)
  let z : Term (Fin 2 ⊕ Fin 6) := X (.inr 5)
  let a := c b s
  let l₁ := lambda (G a) w₁
  let l₂ := lambda (G a) w₂
  ((frob.call ![u,s]).conj ((EFormula.neAtom (a*z*l₁*l₂) 0).conj
    (EFormula.atom (a*z^2) (quartic l₁ x * quartic l₂ y)))).quantify

theorem formula_iff (b u : R) : formula.Holds b u ↔
    ∃ s w₁ w₂ x y z : R, frob.Holds u s ∧
      c b s*z*lambda (G (c b s)) w₁*lambda (G (c b s)) w₂ ≠ 0 ∧
      c b s*z^2 = quartic (lambda (G (c b s)) w₁) x * quartic (lambda (G (c b s)) w₂) y := by
  unfold formula BinaryFormula.Holds
  simp only [EFormula.realize_quantify,Fin.exists_fin_succ_pi,Fin.exists_fin_zero_pi,
    EFormula.realize_conj,EFormula.realize_neAtom,EFormula.realize_atom,realize_pair]
  simp [c,G,lambda,A,quartic,BinaryFormula.Holds]

/-- Nonzero affine ordinates on a common quadratic twist give witnesses for
the original formula. The ordinate in the product equation is d·y₁·y₂/c. -/
theorem of_common_twist {K : Type*} [Field K] {b u s w₁ w₂ x₁ x₂ d y₁ y₂ : K}
    (hs : frob.Holds u s) (hc : c b s ≠ 0) (hl₁ : lambda (G (c b s)) w₁ ≠ 0)
    (hl₂ : lambda (G (c b s)) w₂ ≠ 0) (hd : d ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (h₁ : d*y₁^2 = quartic (lambda (G (c b s)) w₁) x₁)
    (h₂ : d*y₂^2 = c b s * quartic (lambda (G (c b s)) w₂) x₂) :
    formula.Holds b u := by
  let z := d*y₁*y₂/c b s
  have hz : z ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hd hy₁) hy₂) hc
  refine (formula_iff b u).mpr ⟨s,w₁,w₂,x₁,x₂,z,hs,
    mul_ne_zero (mul_ne_zero (mul_ne_zero hc hz) hl₁) hl₂,?_⟩
  rw [← h₁,show quartic (lambda (G (c b s)) w₂) x₂=d*y₂^2/c b s from
    (eq_div_iff hc).mpr (by rw [h₂,mul_comm])]
  dsimp [z]
  field_simp

end
end Fpt.CharThree
