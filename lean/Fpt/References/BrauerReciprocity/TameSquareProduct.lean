import Fpt.References.BrauerReciprocity.TameProductFormula
import Fpt.References.BrauerReciprocity.TameFinitePlace
import Fpt.References.BrauerReciprocity.TameNormCharacter

/-! The quadratic square character of the normed tame symbol has finite
support on all places of the rational function field and sum zero. -/

namespace Fpt.BrauerReciprocity
noncomputable section
attribute [local instance] Classical.decEq
variable {k : Type} [Field k] [Finite k]

def squareBit : Additive kˣ →+ ZMod 2 where
  toFun x := (residueBit k x.toMul).toAdd
  map_zero' := (residueBit k).map_one
  map_add' x y := (residueBit k).map_mul x.toMul y.toMul

def readSquareBit (p : SymbolPlaces k) : TameVector k →+ ZMod 2 :=
  squareBit.comp (Finsupp.applyAddHom p)

def rationalSquareSymbols (a b : (RatFunc k)ˣ) : Place k →₀ ZMod 2 :=
  Finsupp.equivMapDomain tamePlaceEquiv ((Finsupp.mapRange.addMonoidHom squareBit) (rationalSymbols a b))

theorem rationalSquareSymbols_apply (v : SymbolPlaces k) (a b : (RatFunc k)ˣ) :
    rationalSquareSymbols a b (tamePlaceEquiv v) = readSquareBit v (rationalSymbols a b) := by
  simp [rationalSquareSymbols,readSquareBit]

theorem quadratic_product_formula (a b : (RatFunc k)ˣ) : total (rationalSquareSymbols a b)=0 := by
  let w := rationalSymbols a b
  change (Finsupp.equivMapDomain tamePlaceEquiv (w.mapRange squareBit squareBit.map_zero)).sum (fun _ x => x) = 0
  rw [Finsupp.sum_equivMapDomain,Finsupp.sum_mapRange_index (fun _ => rfl)]
  change (∑ i ∈ w.support, squareBit (w i))=0
  rw [← map_sum]
  exact (congrArg squareBit (rational_product_formula a b)).trans squareBit.map_zero

end
end Fpt.BrauerReciprocity
