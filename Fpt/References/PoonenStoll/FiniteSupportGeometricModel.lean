import Fpt.Section03.CharThree.Isotrivial
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! The characteristic-three short equation over an arbitrary valuation
ring.  In particular the value group need not be discrete. -/
namespace Fpt.PoonenStoll.GeometricModel
open Fpt.CharThree WeierstrassCurve IsLocalRing
noncomputable section
variable {K : Type} {Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) {a b : K}

/-- The equation with coefficients in the valuation ring, before passage to
the field of fractions or to the residue field. -/
def equation (ha : v a ≤ 1) (hb : v b ≤ 1) : WeierstrassCurve v.valuationSubring :=
  ⟨0,0,0,-(⟨a,ha⟩ : v.valuationSubring),⟨b,hb⟩⟩

theorem equation_baseChange (ha : v a ≤ 1) (hb : v b ≤ 1) :
    (equation v ha hb).baseChange K = shortModel a b := by
  apply WeierstrassCurve.ext <;> rfl

theorem short_integral (ha : v a ≤ 1) (hb : v b ≤ 1) :
    WeierstrassCurve.IsIntegral v.valuationSubring (shortModel a b) :=
  ⟨equation v ha hb, (equation_baseChange v ha hb).symm⟩

theorem integralModel_eq (ha : v a ≤ 1) (hb : v b ≤ 1)
    [WeierstrassCurve.IsIntegral v.valuationSubring (shortModel a b)] :
    integralModel v.valuationSubring (shortModel a b) = equation v ha hb :=
  WeierstrassCurve.map_injective (FaithfulSMul.algebraMap_injective v.valuationSubring K)
    ((baseChange_integralModel_eq v.valuationSubring (shortModel a b)).trans (equation_baseChange v ha hb).symm)

/-- The discriminant of the integral model is a unit whenever the
coefficient of x is a valuation unit in characteristic three. -/
theorem short_integralModel_elliptic [CharP K 3] (ha : v a = 1)
    [WeierstrassCurve.IsIntegral v.valuationSubring (shortModel a b)] :
    (integralModel v.valuationSubring (shortModel a b)).IsElliptic := by
  constructor
  apply (Valuation.valuationSubring.integers v).isUnit_iff_valuation_eq_one.mpr
  rw [integralModel_Δ_eq,shortModel_discriminant,map_pow,ha,one_pow]

theorem residue_model_eq (ha : v a ≤ 1) (hb : v b ≤ 1)
    [WeierstrassCurve.IsIntegral v.valuationSubring (shortModel a b)] :
    (integralModel v.valuationSubring (shortModel a b)).map (residue v.valuationSubring) =
      shortModel (residue v.valuationSubring ⟨a,ha⟩) (residue v.valuationSubring ⟨b,hb⟩) := by
  rw [integralModel_eq v ha hb]
  apply WeierstrassCurve.ext <;> simp [equation,shortModel,WeierstrassCurve.map]

section Maps
variable {L : Type} {Δ : Type*} [Field L] [LinearOrderedCommGroupWithZero Δ]
  (w : Valuation L Δ) (j : K →+* L) (hv : (w.comap j).IsEquiv v)

/-- Restriction of an embedding to the two valuation rings; coercing
an image to the larger field recovers the original embedding. -/
def integerMap : v.valuationSubring →+* w.valuationSubring :=
  (j.comp v.valuationSubring.subtype).codRestrict w.valuationSubring fun z =>
    hv.le_one_iff_le_one.mpr z.property

@[simp] theorem integerMap_coe (x : v.valuationSubring) :
    (integerMap v w j hv x : L) = j x := rfl

instance : IsLocalHom (integerMap v w j hv) where
  map_nonunit x h := (Valuation.valuationSubring.integers v).isUnit_iff_valuation_eq_one.mpr <|
    hv.eq_one_iff_eq_one.mp ((Valuation.valuationSubring.integers w).isUnit_iff_valuation_eq_one.mp h)

def residueMap : ResidueField v.valuationSubring →+* ResidueField w.valuationSubring :=
  ResidueField.map (integerMap v w j hv)

@[simp] theorem residueMap_residue (x : v.valuationSubring) :
    residueMap v w j hv (residue _ x) = residue _ (integerMap v w j hv x) :=
  ResidueField.map_residue _ _

theorem equation_map (ha : v a ≤ 1) (hb : v b ≤ 1) :
    (equation v ha hb).map (integerMap v w j hv) =
      equation w (a := j a) (b := j b) (hv.le_one_iff_le_one.mpr ha) (hv.le_one_iff_le_one.mpr hb) := by
  apply WeierstrassCurve.ext <;> simp [equation,WeierstrassCurve.map]
  all_goals rfl

end Maps
end
end Fpt.PoonenStoll.GeometricModel
