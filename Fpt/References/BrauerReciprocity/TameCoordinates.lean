import Fpt.References.BrauerReciprocity.TameGenerators

/-! The three possible nonzero coordinates of the generator symbols
are exactly the signed angular-component formula at the finite primes
and at infinity. -/

namespace Fpt.BrauerReciprocity
noncomputable section
attribute [local instance] Classical.decEq
variable {k : Type*} [Field k]

def residueDegree : SymbolPlaces k → ℕ
  | none => 1
  | some p => p.val.natDegree

def generatorOrder : SymbolPlaces k → Generator k → ℤ
  | _, .inl _ => 0
  | none, .inr q => -(q.val.natDegree : ℤ)
  | some p, .inr q => if p=q then 1 else 0

def angularNorm : SymbolPlaces k → Generator k → kˣ
  | none, .inl a => a
  | none, .inr _ => 1
  | some p, .inl a => a^p.val.natDegree
  | some p, .inr q => if h : p=q then 1 else resUnit p q h

private theorem sign_square (d : ℕ) :
    ((-1:kˣ)^d)⁻¹ = (-1:kˣ)^(d*d) := by
  rcases Nat.even_or_odd d with e | o
  · rw [e.neg_one_pow,(e.mul_right d).neg_one_pow,inv_one]
  · rw [o.neg_one_pow,(o.mul o).neg_one_pow,inv_neg,inv_one]

private theorem infinity_sign (d e : ℕ) :
    ((-1:kˣ)^1)^((-(d:ℤ))*(-(e:ℤ))) = (-1:kˣ)^(d*e) := by
  rw [pow_one,neg_mul_neg,← Nat.cast_mul,zpow_natCast]

theorem generatorSymbols_apply (v : SymbolPlaces k) (a b : Generator k) :
    ((generatorSymbols a b) v).toMul = ((-1:kˣ)^residueDegree v)^(generatorOrder v a * generatorOrder v b) *
      (angularNorm v a)^(generatorOrder v b) / (angularNorm v b)^(generatorOrder v a) := by
  classical
  cases a with
  | inl a =>
    cases b with
    | inl b => cases v <;> simp [generatorSymbols,generatorOrder,angularNorm,residueDegree]
    | inr q =>
      cases v with
      | none => simp [generatorSymbols,generatorOrder,constantPrime,angularNorm,symbolCoordinate,residueDegree,Finsupp.single_apply]
      | some p => by_cases h : q=p <;>
          simp_all [generatorSymbols,generatorOrder,constantPrime,angularNorm,symbolCoordinate,residueDegree,Finsupp.single_apply] <;> grind
  | inr p =>
    cases b with
    | inl b =>
      cases v with
      | none => simp [generatorSymbols,generatorOrder,constantPrime,angularNorm,symbolCoordinate,residueDegree,Finsupp.single_apply]
      | some q => by_cases h : p=q <;>
          simp_all [generatorSymbols,generatorOrder,constantPrime,angularNorm,symbolCoordinate,residueDegree,Finsupp.single_apply] <;> grind
    | inr q =>
      by_cases hp : p=q
      · subst q
        cases v with
        | none =>
          simp only [generatorOrder,residueDegree,infinity_sign]
          simp [generatorSymbols,angularNorm,symbolCoordinate,sign_square,Finsupp.single_apply]
        | some r => by_cases hr : r=p <;>
            simp_all [generatorSymbols,generatorOrder,angularNorm,symbolCoordinate,residueDegree,Finsupp.single_apply]
      · cases v with
        | none =>
          simp only [generatorOrder,residueDegree,infinity_sign]
          simp [generatorSymbols,angularNorm,symbolCoordinate,hp,Finsupp.single_apply]
        | some r =>
          by_cases h₁ : r=p <;> by_cases h₂ : r=q <;>
            simp_all [generatorSymbols,generatorOrder,angularNorm,symbolCoordinate,residueDegree,Finsupp.single_apply,div_eq_mul_inv]

end
end Fpt.BrauerReciprocity
