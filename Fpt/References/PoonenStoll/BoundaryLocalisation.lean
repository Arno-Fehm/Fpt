import Fpt.References.PoonenStoll.Alternation
import Fpt.References.PoonenStoll.BoundaryNaturality
import Fpt.References.PoonenStoll.OriginLocalisation

/-! Localizing the Picard obstruction in the characteristic-three application.
For each fixed elliptic torsor, all Sha classes map to locally trivial
2-classes. This is the domain on which the homogeneous-space definition
evaluates local Brauer invariants. -/

namespace Fpt.PoonenStoll
open Fpt.Kummer Fpt.EllipticGalois Fpt.CharThree Fpt.CompletedPlace
noncomputable section

section Restriction
variable {G H A B : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A]
  [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B] [DiscreteTopology B]
  [DistribMulAction H B] [ContinuousSMul H B]

/-- Morphism of the two elliptic divisor presentations after restriction of
automorphisms and extension of the geometric points. -/
def divisorRestriction (z : cocycles G A) (r : H →ₜ* G) (j : A →+ B)
    (hj : ∀ (h : H) (P : A), j (r h • P) = h • j P) :
    Connecting.PresentationMap G H (Divisor.abelMap z)
      (Divisor.abelMap (Divisor.restrictCocycle z r j hj)) where
  group := r.toMonoidHom
  group_continuous := r.continuous
  divisors := Divisor.mapDegreeZero z r j hj
  divisors_continuous := continuous_of_discreteTopology
  divisors_equivariant := Divisor.mapDegreeZero_smul z r j hj
  classes := j
  classes_continuous := continuous_of_discreteTopology
  classes_equivariant := hj
  commutes := Divisor.abelMap_mapDegreeZero z r j hj
end Restriction

attribute [local instance] Classical.decEq

section EllipticCurve
variable {K F : Type} [Field K] [Field F] (W : WeierstrassCurve K) (ι : K →+* F)
  (z : cocycles Gal(SeparableClosure K/K) (Points W (SeparableClosure K)))

/-- The divisor presentation for the same prolongation of the field embedding
that defines localization in the manuscript's H¹. -/
def fieldPresentation :
    Connecting.PresentationMap Gal(SeparableClosure K/K) Gal(SeparableClosure F/F)
      (Divisor.abelMap z) (Divisor.abelMap ((fieldLocalisation W ι).cocycles z)) := by
  letI := ι.toAlgebra
  letI : Algebra K (SeparableClosure F) := ((algebraMap F (SeparableClosure F)).comp ι).toAlgebra
  have : IsScalarTower K F (SeparableClosure F) := IsScalarTower.of_algebraMap_eq' rfl
  let j : SeparableClosure K →ₐ[K] SeparableClosure F := IsSepClosed.lift
  letI := j.toAlgebra
  exact divisorRestriction z (restrictGalois K F (SeparableClosure K) (SeparableClosure F))
    (extendPoints W F (SeparableClosure K) (SeparableClosure F))
    (extendPoints_smul W F (SeparableClosure K) (SeparableClosure F))

/-- Localizing the classes with the divisor presentation agrees with Fpt's
original localization in H¹ of the elliptic point group. -/
theorem fieldPresentation_onHOne (x : HOne (geometricCoboundary W)) :
    (fieldPresentation W ι z).onHOne x = (fieldLocalisation W ι).hOne x := by
  rfl

/-- The restriction on H² of the point-supported principal divisor group. -/
def restrictObstruction :
    Connecting.kernelHTwo (Divisor.abelMap z) (Divisor.abelMap_equivariant z) →+
      Connecting.kernelHTwo (Divisor.abelMap ((fieldLocalisation W ι).cocycles z))
        (Divisor.abelMap_equivariant ((fieldLocalisation W ι).cocycles z)) :=
  (fieldPresentation W ι z).onKernelHTwo _ _

theorem restrict_ellipticBoundary (x : HOne (geometricCoboundary W)) :
    restrictObstruction W ι z (ellipticBoundary z x) =
      ellipticBoundary ((fieldLocalisation W ι).cocycles z) ((fieldLocalisation W ι).hOne x) := by
  exact ((fieldPresentation W ι z).connecting_natural _ _ (Divisor.abelMap_surjective z)
    (Divisor.abelMap_surjective _) x).trans (congrArg (ellipticBoundary _)
      (fieldPresentation_onHOne W ι z x))

end EllipticCurve

variable {k : Type} [Field k] (u v : RatFunc k)
  (z : cocycles Gal(SeparableClosure (RatFunc k)/RatFunc k)
    (Points (shortModel u v) (SeparableClosure (RatFunc k))))

/-- Classes of point-supported principal divisors that vanish in every completion. -/
def locallyTrivialObstructions :
    AddSubgroup (Connecting.kernelHTwo (Divisor.abelMap z) (Divisor.abelMap_equivariant z)) :=
  ⨅ ν : Place k, (restrictObstruction (shortModel u v) (inclusion ν) z).ker

theorem shaBoundary_local (x : shaGroup u v) (ν : Place k) :
    restrictObstruction (shortModel u v) (inclusion ν) z (ellipticBoundary z x.val) = 0 := by
  have hx : (fieldLocalisation (shortModel u v) (inclusion ν)).hOne x.val = 0 :=
    AddSubgroup.mem_iInf.mp x.property ν
  exact (restrict_ellipticBoundary (shortModel u v) (inclusion ν) z x.val).trans
    ((congrArg (ellipticBoundary _) hx).trans (map_zero _))

/-- On Sha the Picard boundary of a second class is locally trivial on the
torsor represented by z. -/
def shaBoundary : shaGroup u v →+ locallyTrivialObstructions u v z :=
  ((ellipticBoundary z).comp (shaGroup u v).subtype).codRestrict _ fun x =>
    AddSubgroup.mem_iInf.mpr (shaBoundary_local u v z x)

theorem shaBoundary_self (x : shaGroup u v)
    (hz : QuotientAddGroup.mk' (geometricCoboundary (shortModel u v)).range z = x.val) :
    shaBoundary u v z x = 0 :=
  Subtype.ext (((congrArg (ellipticBoundary z) hz).symm).trans (ellipticBoundary_self z))

end
end Fpt.PoonenStoll
