import Fpt.References.MilneCasselsTate.ThetaMillerSquare

/-! The mixed level-two identity behind the homogeneous-space row. Its
Miller quotient is the square root, up to the explicit scalar theta
factor, of the coboundary of the vertical sections on the first torsor. -/

namespace Fpt.MilneCasselsTate.Theta
open WeierstrassCurve WeierstrassCurve.Affine Fpt.CharThree Fpt.Kummer Fpt.PoonenStoll
open Fpt.PoonenStoll.PrincipalDivisors Fpt.PoonenStoll.EllipticFunction
noncomputable section
set_option quotPrecheck false
attribute [local instance] Classical.decEq

private theorem compare {U : Type*} [CommGroup U] (p q t s u x y f c : U)
    (translated : t*f = c*u) (first : x^2*s=p*q) (second : y^2*u=t*q) :
    p*f/s = c*(x/y)^2 := by
  have et : t = y^2*u/q := eq_div_iff_mul_eq'.mpr second.symm
  have ep : p = x^2*s/q := eq_div_iff_mul_eq'.mpr first.symm
  have ef : f = c*u/t := eq_div_iff_mul_eq'.mpr ((mul_comm f t).trans translated)
  rw [ef,ep,et]
  exact congrArg Additive.toMul (show
    (2 • Additive.ofMul x + Additive.ofMul s - Additive.ofMul q) +
        (Additive.ofMul c + Additive.ofMul u - (2 • Additive.ofMul y + Additive.ofMul u - Additive.ofMul q)) -
        Additive.ofMul s =
      Additive.ofMul c + 2 • (Additive.ofMul x-Additive.ofMul y) by abel)

private theorem square_without_action {K : Type} [Field K] (E : WeierstrassCurve K)
    (P Q : torsionTwo E.toAffine.Point) :
    (millerFunction E.toAffine P.val Q.val)^2 * sectionUnit E (P+Q).val = sectionUnit E P.val * sectionUnit E Q.val := by
  letI : TopologicalSpace E.toAffine.Point := ⊥
  letI : DiscreteTopology E.toAffine.Point := ⟨rfl⟩
  letI : DistribMulAction PUnit.{1} E.toAffine.Point := {
    smul _ p := p
    one_smul _ := rfl
    mul_smul _ _ _ := rfl
    smul_zero _ := rfl
    smul_add _ _ _ := rfl }
  exact miller_square E (0 : cocycles PUnit.{1} E.toAffine.Point) P Q

variable {K : Type} [Field K] [CharP K 3] {a b : K} [(shortModel a b).IsElliptic]
local notation "W" => shortModel a b
local notation "V" => torsionTwo (shortModel a b).toAffine.Point
local notation "F" => (shortModel a b).toAffine.FunctionField

/-- Take T=z(g), P=w(g), Q=g·w(h). The quotient on the right is exactly
the normalized representative of the homogeneous-space function boundary.
The extra factor in its square lies in the ground field. -/
theorem mixed_section_relation (ha : a ≠ 0) (T P Q : V) :
    sectionUnit W P.val * Units.map (translateFunction W T.val).toRingHom.toMonoidHom (sectionUnit W Q.val) /
      sectionUnit W (P+Q).val = Units.map (algebraMap K F).toMonoidHom (factorUnit ha T.val Q.val) *
        (millerFunction (W).toAffine P.val Q.val / millerFunction (W).toAffine T.val Q.val)^2 := by
  apply compare (sectionUnit W P.val) (sectionUnit W Q.val) (sectionUnit W T.val)
      (sectionUnit W (P+Q).val) (sectionUnit W (T+Q).val)
  · exact Units.ext (section_mul_translation T Q)
  · exact square_without_action W P Q
  · exact square_without_action W T Q

end
end Fpt.MilneCasselsTate.Theta
