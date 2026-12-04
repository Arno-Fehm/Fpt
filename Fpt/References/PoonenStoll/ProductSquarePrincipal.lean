import Fpt.References.PoonenStoll.ProductSquareFunction
import Fpt.References.PoonenStoll.ProductTranslationDescent

/-! For a principal divisor of a short characteristic-three elliptic
curve, the normalized square function is the normalized quotient of the
translated generator by the generator. This also applies over a
nonclosed function field, where the translating point can be generic. -/

namespace Fpt.PoonenStoll.PrincipalDivisors
open WeierstrassCurve WeierstrassCurve.Affine EllipticFunction Divisor Fpt.CharThree Fpt.Kummer
noncomputable section
attribute [local instance] Classical.decEq
variable {K : Type} [Field K] [CharP K 3] {a b : K} [(shortModel a b).IsElliptic]
local notation "W" => shortModel a b
local notation "V" => WeierstrassCurve.toAffine (shortModel a b)
theorem squareFunction_principal {G : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace (V).Point] [IsTopologicalAddGroup (V).Point] [DistribMulAction G (V).Point]
    (z : cocycles G (V).Point) (ha : a ≠ 0) (T : (V).Point) (D : (abelMap z).ker) (f : (V).FunctionFieldˣ)
    (generator : (functionOfPrincipalDivisor V z D).toMul = QuotientGroup.mk f) :
    (squareFunction V z T D.val).toMul = rigidifyUnit V (translateUnits W T f / f) := by
  have hg : functionOfPrincipalDivisor V z D = Additive.ofMul (QuotientGroup.mk f) := congrArg Additive.ofMul generator
  have hc : functionOfPrincipalDivisor V z (squareDifference z T D.val) =
      Additive.ofMul (QuotientGroup.mk (translateUnits W T f / f)) := by
    rw [squareDifference_principal,map_sub,short_translation_over_field ha,hg]
    rfl
  exact congrArg (fun c : Additive (FunctionsModConstants V) => rigidify V c.toMul) hc

end
end Fpt.PoonenStoll.PrincipalDivisors
