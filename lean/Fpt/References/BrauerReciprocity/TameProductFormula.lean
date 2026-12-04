import Fpt.References.BrauerReciprocity.TameGenerators
import Mathlib.Algebra.Group.Hom.Instances

/-! Weil reciprocity on the projective line in its finitely supported
form. The factorization proof includes arbitrary poles and common zeros. -/

namespace Fpt.BrauerReciprocity
noncomputable section
attribute [local instance] Classical.decEq
variable {k : Type*} [Field k]

def tameFactors (a b : Factors k) : TameVector k :=
  extendGenerators (A:=TameVector k) (fun u => extendGenerators (generatorSymbols u) b) a

theorem extend_zero {I A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (s : I → A) (h : ∀ i, f (s i)=0) (v : I →₀ ℤ) : f (extendGenerators s v)=0 := by
  classical
  change f (v.sum fun i n => n • s i)=0
  simp only [Finsupp.sum,map_sum,map_zsmul,h,zsmul_zero,Finset.sum_const_zero]

theorem tame_product_factors (a b : Factors k) : total (tameFactors a b) = 0 := by
  apply extend_zero total _ _ a
  intro u
  exact extend_zero total (generatorSymbols u) (generator_product_formula u) b

def rationalFactors (f : (RatFunc k)ˣ) : Factors k :=
  (evaluateFactors_surjective (Additive.ofMul f)).choose

theorem rationalFactors_spec (f : (RatFunc k)ˣ) :
    evaluateFactors (rationalFactors f) = Additive.ofMul f :=
  (evaluateFactors_surjective (Additive.ofMul f)).choose_spec

/-- The normed tame symbol vector of two nonzero rational functions. -/
def rationalSymbols (f g : (RatFunc k)ˣ) : TameVector k :=
  tameFactors (rationalFactors f) (rationalFactors g)

theorem rational_product_formula (f g : (RatFunc k)ˣ) :
    total (rationalSymbols f g) = 0 := tame_product_factors _ _

end
end Fpt.BrauerReciprocity
