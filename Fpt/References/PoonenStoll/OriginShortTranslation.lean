import Fpt.References.PoonenStoll.OriginTranslationCases
import Fpt.References.PoonenStoll.OriginTangentClass
import Fpt.References.PoonenStoll.VerticalPullback

/-! Canonical rational functions on the smooth characteristic-three
short Weierstrass curves commute with pullback by every translation. -/
namespace Fpt.PoonenStoll.EllipticFunction
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Fpt.CharThree Fpt.Kummer Divisor PrincipalDivisors
attribute [local instance] Classical.decEq
variable {K : Type} [Field K] [CharP K 3] [IsSepClosed K] {a b : K} [(shortModel a b).IsElliptic]
local notation "W" => shortModel a b
local notation "V" => WeierstrassCurve.toAffine (shortModel a b)

theorem short_translation_equivariant (ha : a ≠ 0)
    {G : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace (V).Point] [IsTopologicalAddGroup (V).Point] [DistribMulAction G (V).Point]
    (z : cocycles G (V).Point) (T : (V).Point) (D : (abelMap z).ker) :
    functionOfPrincipalDivisor V z (pullbackPrincipal z T D) =
      translateClasses W T (functionOfPrincipalDivisor V z D) := by
  apply short_translation_of_affine_cases z ha _ _ _ T D
  · intro r s p q ht hp hne
    change functionOfPrincipalDivisor V z _ =
      translateClasses W _ (functionOfPrincipalDivisor V z (verticalDivisor z (.some p q hp)))
    rw [functionOf_verticalDivisor]
    exact congrArg Additive.ofMul (functionOf_translated_vertical_of_x_ne z ht hp hne)
  · intro r s ht hs
    exact vertical_tangent_equivariant z ht hs
  · intro r ht
    change functionOfPrincipalDivisor V z _ =
      translateClasses W _ (functionOfPrincipalDivisor V z (verticalDivisor z (.some r 0 ht)))
    rw [functionOf_verticalDivisor]
    exact congrArg Additive.ofMul (functionOf_translated_vertical_twoTorsion z ht)

end
end Fpt.PoonenStoll.EllipticFunction
