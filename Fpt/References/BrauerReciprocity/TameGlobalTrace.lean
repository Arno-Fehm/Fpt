import Fpt.References.BrauerReciprocity.TamePlaceAngular
import Fpt.References.BrauerReciprocity.TameSquareProduct
import Fpt.References.BrauerReciprocity.TameCharacterCup
import Fpt.References.BrauerReciprocity.LocalTrace

/-! Quadratic Hilbert reciprocity for k(T). For every normalized local
trace, the traced cups of the restricted quadratic characters have
finite support on all completions and sum to zero. -/

namespace Fpt.BrauerReciprocity
open Fpt.CompletedPlace Fpt.MilneTate Fpt.MilneLocalEuler Fpt.MilneLocalEuler.Shapiro
open Fpt.PoonenStoll.Connecting IsLocalRing
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
variable {k : Type} [Field k] [CharP k 3] [Finite k]
local notation "K(" p ")" => FieldAt p
local notation "G(" p ")" => Gal(SeparableClosure (K(p))/K(p))

private local instance placeChar (P : Place k) : CharP (FieldAt P) 3 :=
  charP_of_injective_ringHom (inclusion P).injective 3

theorem trace_generators (v : SymbolPlaces k) (tr : hTwo G(tamePlaceEquiv v) MuTwo →+ ZMod 2)
    (hw : ∃ ξ η : Character G(tamePlaceEquiv v), tr (characterCup ξ η) ≠ 0) (a b : Generator k) :
    traceUnitCup (tamePlaceEquiv v) tr (Additive.ofMul (genUnit a)) (Additive.ofMul (genUnit b)) =
      readSquareBit v (generatorSymbols a b) := by
  let P := tamePlaceEquiv v
  let : Finite (ResidueField (integers (FieldAt P))) := finite_residue_at_place P
  let := neZero_two_at_place P (FieldAt P)
  let s := angularTame Valued.v (tameAngular v a) (tameAngular v b) (generatorOrder v a) (generatorOrder v b)
  have norms : residueNorm v s = ((generatorSymbols a b) v).toMul := by
    change (residueNorm v) (_ * _ / _) = _
    rw [map_div,map_mul,map_zpow,map_zpow,map_zpow,residueNorm_sign,residueNorm_angular,residueNorm_angular]
    exact (generatorSymbols_apply v a b).symm
  have loc := trace_characterCup_tame_at_place P tr hw (tameUniformizer v) (tameUniformizer_value v)
    (tameAngular v a) (tameAngular v b) (generatorOrder v a) (generatorOrder v b)
  rw [← tameAngular_decomposition v b,← tameAngular_decomposition v a] at loc
  have odd : ringChar k≠2 := by rw [ringChar.eq k 3]; decide
  exact loc.trans (congrArg Multiplicative.toAdd ((residueNorm_bit odd v s).symm.trans (congrArg (residueBit k) norms)))

theorem local_characterCup_eq_symbol (P : Place k) (tr : hTwo G(P) MuTwo →+ ZMod 2)
    (nonzero : ∃ ξ η : Character G(P), tr (characterCup ξ η) ≠ 0) (a b : (RatFunc k)ˣ) :
    tr (characterCup (localUnitCharacter P (Additive.ofMul b)) (localUnitCharacter P (Additive.ofMul a))) =
      rationalSquareSymbols a b P := by
  obtain ⟨v,rfl⟩ := tamePlaceEquiv.surjective P
  exact (compare_product_formula (traceUnitCup (tamePlaceEquiv v) tr) (readSquareBit v)
    (trace_generators v tr nonzero) a b).trans (rationalSquareSymbols_apply v a b).symm

/-- Quadratic Hilbert reciprocity, with a single finitely supported
function on the project's actual set of places as its witness. -/
theorem global_quadratic_reciprocity (tr : (P : Place k) → hTwo G(P) MuTwo →+ ZMod 2)
    (nonzero : ∀ P, ∃ ξ η : Character G(P), tr P (characterCup ξ η) ≠ 0) (a b : (RatFunc k)ˣ) :
    ∃ support : Place k →₀ ZMod 2, total support = 0 ∧ ∀ P,
      tr P (characterCup (localUnitCharacter P (Additive.ofMul b)) (localUnitCharacter P (Additive.ofMul a))) = support P :=
  ⟨rationalSquareSymbols a b,quadratic_product_formula a b,fun P => local_characterCup_eq_symbol P _ (nonzero P) a b⟩

end
end Fpt.BrauerReciprocity
