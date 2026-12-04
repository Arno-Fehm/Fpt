import Fpt.References.MilneCasselsTate.ThetaGalois
import Fpt.References.PoonenStoll.AngularTwisted

/-! The two-covering itself splits its theta obstruction. Over a field
where the covering has a point, evaluation at that point splits the map
from the scalar Brauer group and the period-index obstruction vanishes. -/

namespace Fpt.MilneCasselsTate.Theta
open WeierstrassCurve WeierstrassCurve.Affine Fpt.CharThree Fpt.Kummer Fpt.MilneTate
open Fpt.PoonenStoll Fpt.PoonenStoll.Connecting Fpt.EllipticGalois Fpt.MilneLocalEuler
open Fpt.PoonenStoll.EllipticFunction Fpt.PoonenStoll.PrincipalDivisors
open scoped WeierstrassCurve.Affine
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
attribute [local instance] Classical.decEq

private theorem multiplication_model {L : Type} [Field L] [CharP L 3] [dec : DecidableEq L]
    {E : WeierstrassCurve L} [E.IsElliptic] {c d : L} (he : E=shortModel c d) (P Q : torsionTwo E.toAffine.Point) :
    (sectionUnit E P.val : E.toAffine.FunctionField) * translateFunction E P.val (sectionUnit E Q.val : E.toAffine.FunctionField) =
      algebraMap L E.toAffine.FunctionField (factor c P.val Q.val) * (sectionUnit E (P.val+Q.val) : E.toAffine.FunctionField) := by
  have hd : dec = Classical.decEq L := Subsingleton.elim _ _
  subst dec; subst E
  exact section_mul_translation P Q

variable {K : Type} [Field K] [CharP K 3] {a b : K} (ha : a ≠ 0) [(shortModel a b).IsElliptic]
local notation "E" => shortModel a b
local notation "S" => SeparableClosure K
local notation "G" => Gal(SeparableClosure K/K)
local notation "A" => Points (shortModel a b) (SeparableClosure K)
local notation "j" => algebraMap K S
local notation "U" => ((shortModel a b).toAffine⁄(SeparableClosure K))
local notation "F" => ((shortModel a b).toAffine⁄(SeparableClosure K)).FunctionField
local instance : ((shortModel a b).toAffine⁄(SeparableClosure K)).IsElliptic :=
  inferInstanceAs (((shortModel a b).map (algebraMap K (SeparableClosure K))).IsElliptic)

private theorem section_galois (σ : G) (P : A) :
    coefficientEquiv E σ (sectionUnit U P : F) = (sectionUnit U (σ • P) : F) := by
  cases P with
  | zero => exact map_one _
  | some r y hr =>
    change coefficientEquiv E σ (vertical (U).toAffine r).val = (vertical (U).toAffine (σ r)).val
    rw [vertical_val,vertical_val]
    exact ((coefficientEquiv E σ).map_sub _ _).trans
      (congrArg₂ (·-·) (coefficientEquiv_x E σ) (coefficientEquiv_constant E σ r))

/-- In the function field of the covering, the function X-r at the
two-torsion cocycle value gives an explicit null-homotopy. -/
theorem periodIndexObstruction_splits (z : torsionTwo (cocycles G A)) :
    (torsorFunctionFieldAction E z.val).constantHTwo
      (periodIndexObstruction ha (QuotientAddGroup.mk' _ z)) = 0 := by
  let ρ := torsorFunctionFieldAction E z.val
  let u := torsionCocyclesEquiv G A z
  let sec : A → ρ.Functions := fun P => Additive.ofMul (sectionUnit U P)
  let s : C(G,ρ.Functions) := ⟨fun g => sec (z.val.val g),
    (show Continuous sec from continuous_of_discreteTopology).comp z.val.property.1⟩
  rw [periodIndexObstruction_mk]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨s,?_⟩
  apply Subtype.ext; apply ContinuousMap.ext; rintro ⟨g,h⟩
  apply congrArg Additive.ofMul
  apply Units.ext
  change ((sectionUnit U (z.val.val g) *
    Units.map (twistedAction E z.val g).toRingHom.toMonoidHom (sectionUnit U (z.val.val h)) /
    sectionUnit U (z.val.val (g*h)) : Fˣ) : F) = _
  rw [Units.val_div_eq_div_val,Units.val_mul]
  change ((sectionUnit U (z.val.val g) : F)*twistedAction E z.val g (sectionUnit U (z.val.val h) : F)) /
    (sectionUnit U (z.val.val (g*h)) : F) =
      algebraMap S F (factor (j a) (z.val.val g) (g • z.val.val h))
  apply (div_eq_iff (sectionUnit U (z.val.val (g*h))).ne_zero).mpr
  have hg : -(z.val.val g) = z.val.val g := neg_eq_iff_add_eq_zero.mpr <| by
    simpa only [two_nsmul] using (show 2 • z.val.val g = 0 from (u.val g).property)
  have act : twistedAction E z.val g (sectionUnit U (z.val.val h) : F) =
      translateFunction U (z.val.val g) (sectionUnit U (g • z.val.val h) : F) :=
    (twistedAction_apply E z.val g _).trans <| (congrArg (translateFunction U (-(z.val.val g))) (section_galois g _)).trans
      (congrArg (fun P : A => translateFunction U P (sectionUnit U (g • z.val.val h) : F)) hg)
  have mult := @multiplication_model S inferInstance inferInstance inferInstance U
    (inferInstanceAs (((E).map j).IsElliptic)) _ _ (shortModel_map _ _ _) (u.val g) (g • u.val h)
  exact (congrArg (fun v : F => (sectionUnit U (z.val.val g) : F)*v) act).trans <| mult.trans <|
    congrArg (fun P : A => algebraMap S F (factor (j a) (z.val.val g) (g • z.val.val h)) *
      (sectionUnit U P : F)) (z.val.property.2 g h).symm

/-- Kummer classes of rational points have zero period-index obstruction. -/
theorem periodIndexObstruction_zero_of_forget (x : HOneTwo (geometricCoboundary E))
    (hx : forget (geometricCoboundary E) x = 0) : periodIndexObstruction ha x = 0 := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  have h : (QuotientAddGroup.mk' _ z.val : HOne (geometricCoboundary E)) = 0 := hx
  obtain ⟨P,hP⟩ := (Divisor.class_zero_iff_fixed_point z.val).mp h
  exact (constantHTwo_injective_of_fixedPoint E z.val P hP) ((periodIndexObstruction_splits ha z).trans (map_zero _).symm)

end
end Fpt.MilneCasselsTate.Theta
