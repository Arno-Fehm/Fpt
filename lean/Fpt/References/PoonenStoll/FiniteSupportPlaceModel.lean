import Fpt.References.PoonenStoll.FiniteSupportGeometricModel
import Fpt.References.PoonenStoll.FiniteSupportGeometricCoefficients
import TauCeti.NumberTheory.LocalField.Henselian

/-! The completed and geometric valuation rings of a manuscript place,
and their good characteristic-three Weierstrass models. -/
namespace Fpt.PoonenStoll.GeometricModel
open Fpt.CharThree Fpt.CompletedPlace Fpt.MilneTate.BrauerLocal Fpt.BrauerReciprocity
open ValuativeRel TauCeti WeierstrassCurve IsLocalRing
noncomputable section
variable {k : Type} [Field k] [Finite k] (p : Place k)
local instance : ValuativeRel (FieldAt p) := placeValuativeRel p
local instance : IsNonarchimedeanLocalField (FieldAt p) := placeIsLocalField p
local instance : ValuativeRel (SeparableClosure (FieldAt p)) :=
  algebraicExtensionValuativeRel (FieldAt p) (SeparableClosure (FieldAt p))
local instance : ValuativeExtension (FieldAt p) (SeparableClosure (FieldAt p)) :=
  algebraicExtension_valuativeExtension (FieldAt p) (SeparableClosure (FieldAt p))

abbrev localValue := valuation (FieldAt p)
abbrev geometricValue := valuation (SeparableClosure (FieldAt p))
abbrev geometricInclusion := algebraMap (FieldAt p) (SeparableClosure (FieldAt p))

theorem compatible : ((geometricValue p).comap (geometricInclusion p)).IsEquiv (localValue p) :=
  ValuativeRel.isEquiv _ _

theorem localValue_le_one (c : RatFunc k) : localValue p (inclusion p c) ≤ 1 ↔ p.val c ≤ 1 := by
  let v : Valuation (FieldAt p) Fpt.CompletedPlace.Γ := Valued.v
  let : v.Compatible := .ofValuation v
  rw [← value_inclusion p c]
  exact (ValuativeRel.isEquiv (localValue p) v).le_one_iff_le_one

theorem localValue_eq_one (c : RatFunc k) : localValue p (inclusion p c) = 1 ↔ p.val c = 1 := by
  let v : Valuation (FieldAt p) Fpt.CompletedPlace.Γ := Valued.v
  let : v.Compatible := .ofValuation v
  rw [← value_inclusion p c]
  exact (ValuativeRel.isEquiv (localValue p) v).eq_one_iff_eq_one

theorem henselian : HenselianLocalRing (localValue p).valuationSubring :=
  inferInstanceAs (HenselianLocalRing 𝒪[FieldAt p])

theorem finite_residue : Finite (ResidueField (localValue p).valuationSubring) :=
  inferInstanceAs (Finite 𝓀[FieldAt p])

theorem residue_card : Nat.card (ResidueField (localValue p).valuationSubring) =
    Nat.card k ^ (Fpt.MilneTate.curvePlace k p).deg := place_residueField_card p

abbrev completionCurve (a b : RatFunc k) := (shortModel a b).map (inclusion p)
abbrev geometricCurve (a b : RatFunc k) := (completionCurve p a b).map (geometricInclusion p)
abbrev geometricCoefficient (a : RatFunc k) := geometricInclusion p (inclusion p a)

theorem geometricCurve_eq (a b : RatFunc k) : geometricCurve p a b =
    shortModel (geometricCoefficient p a) (geometricCoefficient p b) := by
  rw [geometricCurve,completionCurve,shortModel_map,shortModel_map]

private theorem elliptic_of_eq {K Γ : Type} [Field K] [CharP K 3] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (W : WeierstrassCurve K) {a b : K} (eq : W = shortModel a b) (ha : v a = 1)
    [WeierstrassCurve.IsIntegral v.valuationSubring W] : (integralModel v.valuationSubring W).IsElliptic := by
  subst W
  exact short_integralModel_elliptic v ha

private theorem residue_eq_of_eq {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (W : WeierstrassCurve K) {a b : K} (eq : W = shortModel a b)
    (ha : v a ≤ 1) (hb : v b ≤ 1) [WeierstrassCurve.IsIntegral v.valuationSubring W] :
    (integralModel v.valuationSubring W).map (residue v.valuationSubring) =
      shortModel (residue v.valuationSubring ⟨a,ha⟩) (residue v.valuationSubring ⟨b,hb⟩) := by
  subst W
  exact residue_model_eq v ha hb

variable {a b : RatFunc k}

theorem local_integral (ha : p.val a ≤ 1) (hb : p.val b ≤ 1) :
    WeierstrassCurve.IsIntegral (localValue p).valuationSubring (completionCurve p a b) := by
  rw [completionCurve,shortModel_map]
  exact short_integral _ ((localValue_le_one p a).mpr ha) ((localValue_le_one p b).mpr hb)

theorem local_elliptic [CharP k 3] (ha : p.val a = 1)
    [WeierstrassCurve.IsIntegral (localValue p).valuationSubring (completionCurve p a b)] :
    (integralModel (localValue p).valuationSubring (completionCurve p a b)).IsElliptic := by
  let : CharP (FieldAt p) 3 := ((inclusion p).charP_iff_charP 3).mp inferInstance
  exact elliptic_of_eq _ _ (shortModel_map _ _ _) ((localValue_eq_one p a).mpr ha)

theorem geometric_le_one {c : RatFunc k} (h : p.val c ≤ 1) :
    geometricValue p (geometricCoefficient p c) ≤ 1 :=
  (compatible p).le_one_iff_le_one.mpr ((localValue_le_one p c).mpr h)

theorem geometric_eq_one {c : RatFunc k} (h : p.val c = 1) :
    geometricValue p (geometricCoefficient p c) = 1 :=
  (compatible p).eq_one_iff_eq_one.mpr ((localValue_eq_one p c).mpr h)

theorem geometric_integral (ha : p.val a ≤ 1) (hb : p.val b ≤ 1) :
    WeierstrassCurve.IsIntegral (geometricValue p).valuationSubring (geometricCurve p a b) := by
  rw [geometricCurve_eq]
  exact short_integral _ (geometric_le_one p ha) (geometric_le_one p hb)

theorem geometric_elliptic [CharP k 3] (ha : p.val a = 1)
    [WeierstrassCurve.IsIntegral (geometricValue p).valuationSubring (geometricCurve p a b)] :
    (integralModel (geometricValue p).valuationSubring (geometricCurve p a b)).IsElliptic := by
  let : CharP (FieldAt p) 3 := ((inclusion p).charP_iff_charP 3).mp inferInstance
  let : CharP (SeparableClosure (FieldAt p)) 3 := ((geometricInclusion p).charP_iff_charP 3).mp inferInstance
  exact elliptic_of_eq _ _ (geometricCurve_eq p a b) (geometric_eq_one p ha)

theorem local_residue_model (ha : p.val a ≤ 1) (hb : p.val b ≤ 1)
    [WeierstrassCurve.IsIntegral (localValue p).valuationSubring (completionCurve p a b)] :
    (integralModel (localValue p).valuationSubring (completionCurve p a b)).map (residue _) =
      shortModel (residue _ ⟨inclusion p a,(localValue_le_one p a).mpr ha⟩)
        (residue _ ⟨inclusion p b,(localValue_le_one p b).mpr hb⟩) :=
  residue_eq_of_eq _ _ (shortModel_map _ _ _) _ _

theorem geometric_residue_model (ha : p.val a ≤ 1) (hb : p.val b ≤ 1)
    [WeierstrassCurve.IsIntegral (geometricValue p).valuationSubring (geometricCurve p a b)] :
    (integralModel (geometricValue p).valuationSubring (geometricCurve p a b)).map (residue _) =
      shortModel (residue _ ⟨geometricCoefficient p a,geometric_le_one p ha⟩)
        (residue _ ⟨geometricCoefficient p b,geometric_le_one p hb⟩) :=
  residue_eq_of_eq _ _ (geometricCurve_eq p a b) _ _

/-- A fixed finite set contains all places where either hypothesis on the
coefficients can fail. The constant term is allowed to be zero. -/
theorem finite_bad_models (a b : RatFunc k) (ha : a ≠ 0) :
    {p : Place k | ¬ (p.val a = 1 ∧ p.val b ≤ 1)}.Finite := by
  classical
  obtain ⟨S,hS⟩ := algebraic_units_away (k := k) ({Units.mk0 a ha} : Finset (RatFunc k)ˣ)
  obtain ⟨T,hT⟩ := algebraic_integral_away (k := k) (Algebra.IsIntegral.isIntegral (R := RatFunc k) b)
  apply (S ∪ T).finite_toSet.subset
  intro p hp
  by_contra ht
  have hST : p ∉ S ∧ p ∉ T := Finset.notMem_union.mp ht
  exact hp ⟨hS p hST.1 p.val (fun _ h => h) _ (Finset.mem_singleton_self _),
    hT p hST.2 p.val (fun _ h => h)⟩

end
end Fpt.PoonenStoll.GeometricModel
