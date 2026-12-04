import Fpt.References.BrauerReciprocity.TameProductFormula

/-! Comparison with a local bimultiplicative symbol can be checked on
the constant and prime generators in each variable. -/

namespace Fpt.BrauerReciprocity
noncomputable section
attribute [local instance] Classical.decEq
variable {k : Type*} [Field k]
variable {D : Type*} [AddCommGroup D]

private theorem compare_extend {I A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (s : I → A) (t : I → B) (h : ∀ i, f (s i) = t i) (w : I →₀ ℤ) :
    f (extendGenerators s w) = extendGenerators t w := by
  classical
  change f (w.sum fun i n => n • s i) = w.sum fun i n => n • t i
  simp only [Finsupp.sum,map_sum,map_zsmul,h]

private def atRight {A B : Type*} [AddCommGroup A] [AddCommGroup B] (b : A) :
    (A →+ B) →+ B where
  toFun f := f b
  map_zero' := rfl
  map_add' _ _ := rfl

theorem compare_product_formula (H : Additive (RatFunc k)ˣ →+ Additive (RatFunc k)ˣ →+ D)
    (read : TameVector k →+ D) (gens : ∀ a b : Generator k,
      H (Additive.ofMul (genUnit a)) (Additive.ofMul (genUnit b)) = read (generatorSymbols a b))
    (f g : (RatFunc k)ˣ) : H (Additive.ofMul f) (Additive.ofMul g) = read (rationalSymbols f g) := by
  let a := rationalFactors f
  let b := rationalFactors g
  have hr (u : Generator k) :
      H (Additive.ofMul (genUnit u)) (evaluateFactors b) = read (extendGenerators (generatorSymbols u) b) :=
    (compare_extend (H (Additive.ofMul (genUnit u))) _ _ (gens u) b).trans
      (compare_extend (A:=TameVector k) (B:=D) read (generatorSymbols u)
        (fun i => read (generatorSymbols u i)) (fun _ => rfl) b).symm
  calc
    _ = H (evaluateFactors a) (evaluateFactors b) :=
      congrArg₂ (fun x y => H x y) (rationalFactors_spec f).symm (rationalFactors_spec g).symm
    _ = extendGenerators (fun u => read (extendGenerators (generatorSymbols u) b)) a :=
      compare_extend ((atRight (evaluateFactors b)).comp H) _ _ hr a
    _ = _ := (compare_extend read (fun u => extendGenerators (generatorSymbols u) b) _
      (fun _ => rfl) a).symm

end
end Fpt.BrauerReciprocity
