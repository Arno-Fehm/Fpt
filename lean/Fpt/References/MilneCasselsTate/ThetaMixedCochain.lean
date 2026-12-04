import Fpt.References.MilneCasselsTate.ThetaMillerComparison
import Fpt.References.MilneCasselsTate.ThetaTorsor
import Fpt.References.PoonenStoll.MillerBoundary
import Fpt.References.PoonenStoll.ShortTorsorCoordinates

/-! The normalized Miller representative of the homogeneous-space
boundary on two-coverings is related to the actual vertical-section
coboundary by the scalar factor of the two-theta group. -/

namespace Fpt.MilneCasselsTate.Theta
open WeierstrassCurve WeierstrassCurve.Affine Fpt.CharThree Fpt.Kummer Fpt.PoonenStoll
open Fpt.PoonenStoll.EllipticFunction Fpt.PoonenStoll.PrincipalDivisors Fpt.PoonenStoll.Connecting
open Fpt.PoonenStoll.HomogeneousSpace Fpt.EllipticGalois
open scoped WeierstrassCurve.Affine
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1300000
attribute [local instance] Classical.decEq

private theorem mixed_model {L : Type} [Field L] [CharP L 3] [dec : DecidableEq L]
    {E : WeierstrassCurve L} [E.IsElliptic] {c d : L} (he : E=shortModel c d) (hc : c ≠ 0)
    (T P Q : torsionTwo E.toAffine.Point) :
    sectionUnit E P.val * Units.map (translateFunction E T.val).toRingHom.toMonoidHom (sectionUnit E Q.val) /
      sectionUnit E (P+Q).val = Units.map (algebraMap L E.toAffine.FunctionField).toMonoidHom (factorUnit hc T.val Q.val) *
        (millerFunction E.toAffine P.val Q.val / millerFunction E.toAffine T.val Q.val)^2 := by
  have hd : dec = Classical.decEq L := Subsingleton.elim _ _
  subst dec; subst E
  exact mixed_section_relation hc T P Q

variable {K : Type} [Field K] [CharP K 3] {a b : K} (ha : a ≠ 0) [(shortModel a b).IsElliptic]
local notation "E" => shortModel a b
local notation "S" => SeparableClosure K
local notation "G" => Gal(SeparableClosure K/K)
local notation "A" => Points (shortModel a b) (SeparableClosure K)
local notation "U" => ((shortModel a b).toAffine⁄(SeparableClosure K))
local notation "F" => ((shortModel a b).toAffine⁄(SeparableClosure K)).FunctionField
local instance : ((shortModel a b).toAffine⁄(SeparableClosure K)).IsElliptic :=
  inferInstanceAs (((shortModel a b).map (algebraMap K (SeparableClosure K))).IsElliptic)

/-- In the actual twisted function module, this global two-cochain
projects to the canonical homogeneous-space boundary. -/
def millerUnit (z w : cocycles G A) (g h : G) : (torsorFunctionFieldAction E z).Functions :=
  Additive.ofMul (millerFunction U (w.val g) (g • w.val h) / millerFunction U (z.val g) (g • w.val h))

theorem millerUnit_projects (z w : cocycles G A) (g h : G) :
    let c := shortTorsorCoordinates a b ha z
    c.functions.modConstants (millerUnit z w g h) = (millerBoundaryCocycle c w).val (g,h) :=
  (millerBoundary_apply _ _ _ _).symm

private theorem section_conjugate (σ : G) (P : A) :
    coefficientEquiv E σ (sectionUnit U P : F) = (sectionUnit U (σ • P) : F) := by
  cases P with
  | zero => exact map_one _
  | some r y hr =>
    change coefficientEquiv E σ (vertical (U).toAffine r).val = (vertical (U).toAffine (σ r)).val
    rw [vertical_val,vertical_val]
    exact ((coefficientEquiv E σ).map_sub _ _).trans
      (congrArg₂ (·-·) (coefficientEquiv_x E σ) (coefficientEquiv_constant E σ r))

/-- The scalar part of the doubled Miller function is the same explicit
factor whose commutator gives the local Weil cup. -/
theorem mixed_cocycle_identity (z w : torsionTwo (cocycles G A)) (g h : G) :
    let ρ := torsorFunctionFieldAction E z.val
    let u := torsionCocyclesEquiv G A z
    let v := torsionCocyclesEquiv G A w
    let sec (p : A) : ρ.Functions := Additive.ofMul (sectionUnit U p)
    sec (w.val.val g) + g • sec (w.val.val h) - sec (w.val.val (g*h)) =
      ρ.constants ((geometricFactors (b:=b) ha).val (u.val g) (g • v.val h)) +
        2 • millerUnit z.val w.val g h := by
  let u := torsionCocyclesEquiv G A z
  let v := torsionCocyclesEquiv G A w
  have hac : algebraMap K S a ≠ 0 := (map_ne_zero _).mpr ha
  have hg : -(z.val.val g) = z.val.val g := neg_eq_iff_add_eq_zero.mpr <| by
    simpa only [two_nsmul] using (show 2 • z.val.val g = 0 from (u.val g).property)
  have eq := @mixed_model S inferInstance inferInstance inferInstance U
    (inferInstanceAs (((E).map (algebraMap K S)).IsElliptic)) _ _ (shortModel_map _ _ _) hac (u.val g) (v.val g) (g • v.val h)
  have act : Units.map (twistedAction E z.val g).toRingHom.toMonoidHom (sectionUnit U (w.val.val h)) =
      Units.map (translateFunction U (z.val.val g)).toRingHom.toMonoidHom (sectionUnit U (g • w.val.val h)) := Units.ext <|
    (twistedAction_apply E z.val g _).trans <| (congrArg (translateFunction U (-(z.val.val g))) (section_conjugate g _)).trans
      (congrArg (fun P : A => translateFunction U P (sectionUnit U (g • w.val.val h) : F)) hg)
  apply congrArg Additive.ofMul
  exact (congrArg₂ (fun (t : Fˣ) (P : A) => sectionUnit U (w.val.val g)*t/sectionUnit U P) act
    (w.val.property.2 g h)).trans eq

end
end Fpt.MilneCasselsTate.Theta
