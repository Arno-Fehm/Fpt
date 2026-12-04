import Fpt.References.PoonenStoll.OriginShortTranslation
import Fpt.References.PoonenStoll.TwistedDivisors

/-! The origin, affine coordinates and the twisted action provide all of
the geometric data in the homogeneous-space construction for the curves in §3.3. -/

namespace Fpt.PoonenStoll.HomogeneousSpace
noncomputable section
open Fpt.CharThree Fpt.Kummer Fpt.EllipticGalois EllipticFunction Divisor PrincipalDivisors
open scoped WeierstrassCurve.Affine
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

private theorem baseChangedTranslation {L : Type} [Field L] [CharP L 3] [IsSepClosed L]
    [dec : DecidableEq L] (V : WeierstrassCurve L) [V.IsElliptic] {a b : L}
    (h : V = shortModel a b) (ha : a ≠ 0)
    {G : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace V.toAffine.Point]
    [IsTopologicalAddGroup V.toAffine.Point] [DistribMulAction G V.toAffine.Point]
    (z : cocycles G V.toAffine.Point) (T : V.toAffine.Point) (D : (abelMap z).ker) :
    functionOfPrincipalDivisor V.toAffine z (pullbackPrincipal z T D) =
      translateClasses V T (functionOfPrincipalDivisor V.toAffine z D) := by
  -- Over a separable closure the geometric points can use the subtype's equality decision.
  have hd : dec = Classical.decEq L := Subsingleton.elim _ _
  subst dec
  subst V
  exact short_translation_equivariant ha z T D

variable {K : Type} [Field K] [CharP K 3] (a b : K) (ha : a ≠ 0)

include ha in
private theorem shortModelTranslation [(shortModel a b).IsElliptic]
    (z : cocycles Gal(SeparableClosure K/K) (Points (shortModel a b) (SeparableClosure K)))
    (T : Points (shortModel a b) (SeparableClosure K)) (D : (abelMap z).ker) :
    divisorFunction (shortModel a b) z (torsorFunctionFieldAction (shortModel a b) z)
        (pullbackPrincipal z T D) =
      translateClasses ((shortModel a b).map (algebraMap K (SeparableClosure K))) T
        (divisorFunction (shortModel a b) z (torsorFunctionFieldAction (shortModel a b) z) D) := by
  have ha' : algebraMap K (SeparableClosure K) a ≠ 0 := by
    simpa only [map_zero] using (algebraMap K (SeparableClosure K)).injective.ne ha
  exact @baseChangedTranslation (SeparableClosure K) inferInstance inferInstance inferInstance inferInstance
    ((shortModel a b).map (algebraMap K (SeparableClosure K))) inferInstance _ _ (shortModel_map _ _ _) ha'
    Gal(SeparableClosure K/K) inferInstance inferInstance
    (inferInstanceAs (TopologicalSpace (Points (shortModel a b) (SeparableClosure K))))
    (inferInstanceAs (IsTopologicalAddGroup (Points (shortModel a b) (SeparableClosure K))))
    (inferInstanceAs (DistribMulAction Gal(SeparableClosure K/K) (Points (shortModel a b) (SeparableClosure K))))
    z T D

/-- Canonical function coordinates on every torsor of a short elliptic curve in
characteristic three. The Galois action and the divisor compatibility are proved. -/
def shortTorsorCoordinates
    (z : cocycles Gal(SeparableClosure K/K) (Points (shortModel a b) (SeparableClosure K))) :
    TorsorCoordinates (shortModel a b) z := by
  letI : (shortModel a b).IsElliptic := shortModel_elliptic ha
  exact coordinatesOfTranslation (shortModel a b) z (shortModelTranslation a b ha z)

end
end Fpt.PoonenStoll.HomogeneousSpace
