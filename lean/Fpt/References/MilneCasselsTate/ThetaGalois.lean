import Fpt.References.MilneCasselsTate.ThetaExtension
import Fpt.References.MilneCasselsTate.ThetaObstruction
import Fpt.References.MilneTate.CupElliptic

/-! The period-index obstruction and its polarization for the short model,
on the project's actual Kummer and Brauer groups. The scalar two-cocycle
is obtained from the theta functions on the geometric elliptic curve. -/

namespace Fpt.MilneCasselsTate.Theta
open WeierstrassCurve WeierstrassCurve.Affine Fpt.CharThree Fpt.Kummer Fpt.MilneTate
open Fpt.PoonenStoll Fpt.PoonenStoll.Connecting Fpt.EllipticGalois Fpt.MilneLocalEuler
open scoped WeierstrassCurve.Affine
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
attribute [local instance] Classical.decEq

private theorem assoc_model {L : Type} [Field L] [CharP L 3] [dec : DecidableEq L]
    {E : WeierstrassCurve L} [E.IsElliptic] {c d : L} (he : E=shortModel c d) (hc : c ≠ 0)
    (P Q R : torsionTwo E.toAffine.Point) :
    factorUnit hc P.val Q.val * factorUnit hc (P+Q).val R.val =
      factorUnit hc Q.val R.val * factorUnit hc P.val (Q+R).val := by
  have hd : dec = Classical.decEq L := Subsingleton.elim _ _
  subst dec; subst E
  exact Units.ext (factor_assoc P Q R)

private theorem commutator_model {L : Type} [Field L] [CharP L 3] [dec : DecidableEq L]
    {E : WeierstrassCurve L} [E.IsElliptic] {c d : L} (he : E=shortModel c d) (hc : c ≠ 0)
    [IsAddKleinFour (torsionTwo E.toAffine.Point)] (P Q : torsionTwo E.toAffine.Point) :
    factorUnit hc P.val Q.val / factorUnit hc Q.val P.val =
      (muTwoSign L (weilTwo (torsionTwo E.toAffine.Point) P Q)).toMul := by
  have hd : dec = Classical.decEq L := Subsingleton.elim _ _
  subst dec; subst E
  exact factor_commutator hc P Q

variable {K : Type} [Field K] [CharP K 3] {a b : K} (ha : a ≠ 0)
local notation "E" => shortModel a b
local notation "S" => SeparableClosure K
local notation "G" => Gal(SeparableClosure K/K)
local notation "A" => Points (shortModel a b) (SeparableClosure K)
local notation "V" => GeometricTwo (shortModel a b)
local notation "j" => algebraMap K S

include ha in
private theorem geometric_ne : j a ≠ 0 := by simpa only [map_zero] using (algebraMap K S).injective.ne ha

private theorem factor_galois (σ : G) (P Q : A) :
    factor (j a) (σ • P) (σ • Q) = σ (factor (j a) P Q) := by
  cases P with
  | zero => exact (map_one σ).symm
  | some r y hr =>
    cases Q with
    | zero => exact (map_one σ).symm
    | some s z hs =>
      change factor (j a) (.some (σ.toAlgHom r) (σ.toAlgHom y) _) (.some (σ.toAlgHom s) (σ.toAlgHom z) _) =
        σ (factor (j a) (.some r y hr) (.some s z hs))
      simp only [factor,AlgEquiv.coe_algHom,σ.injective.eq_iff]
      split <;> simp only [map_neg, σ.commutes, map_sub]

variable [(shortModel a b).IsElliptic]

def geometricFactors : Factors G V (Brauer.Scalars K) where
  val P Q := Additive.ofMul (factorUnit (geometric_ne ha) P.val Q.val)
  assoc P Q R := congrArg Additive.ofMul <|
    @assoc_model S inferInstance inferInstance inferInstance ((E).map j) inferInstance _ _ (shortModel_map _ _ _)
      (geometric_ne ha) P Q R
  equivariant σ P Q := congrArg Additive.ofMul (Units.ext (factor_galois σ P.val Q.val))

def scalarWeil [IsAddKleinFour V] : V →+ V →+ Brauer.Scalars K :=
  (AddMonoidHom.compHom (show MuTwo →+ Brauer.Scalars K from muTwoSign S)).comp (weilTwo V)

private theorem scalarWeil_apply [IsAddKleinFour V] (P Q : V) :
    scalarWeil P Q = muTwoSign S (weilTwo V P Q) := rfl

theorem scalarWeil_smul [IsAddKleinFour V] (σ : G) (P Q : V) :
    scalarWeil (σ • P) (σ • Q) = σ • scalarWeil P Q := by
  rw [scalarWeil_apply,scalarWeil_apply,weilTwo_equivariant]
  apply congrArg Additive.ofMul
  exact Units.ext (signUnit_map σ.toRingHom _).symm

theorem geometric_commutator [IsAddKleinFour V] (P Q : V) :
    (geometricFactors (b := b) ha).val P Q - (geometricFactors ha).val Q P = scalarWeil P Q :=
  congrArg Additive.ofMul <| @commutator_model S inferInstance inferInstance inferInstance ((E).map j)
    inferInstance _ _ (shortModel_map _ _ _) (geometric_ne ha) (inferInstanceAs (IsAddKleinFour V)) P Q

def periodIndexObstruction (x : HOneTwo (geometricCoboundary E)) : Brauer.Group K :=
  (geometricFactors (b := b) ha).obstruction (hOneTwoEquivContinuous G A x)

theorem periodIndexObstruction_mk (z : torsionTwo (cocycles G A)) :
    periodIndexObstruction ha (QuotientAddGroup.mk' _ z) =
      (geometricFactors (b := b) ha).obstructionValue (torsionCocyclesEquiv G A z) := by
  letI : IsAddKleinFour V := geometricKlein E
  exact (geometricFactors ha).obstruction_mk scalarWeil scalarWeil_smul (geometric_commutator ha) _

end
end Fpt.MilneCasselsTate.Theta
