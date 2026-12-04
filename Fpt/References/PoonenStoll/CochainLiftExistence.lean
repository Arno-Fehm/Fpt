import Fpt.References.PoonenStoll.CanonicalEvaluation
import Fpt.References.PoonenStoll.PrincipalCochainLift

/-! Equivalence of the cohomological lift in the homogeneous-space
definition and the divisor-and-function lift on representatives. -/
namespace Fpt.PoonenStoll.HomogeneousSpace
noncomputable section
open Fpt.CharThree Fpt.Kummer Fpt.EllipticGalois Fpt.CompletedPlace
open scoped DirectSum nonZeroDivisors
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
variable {k : Type} [Field k] {a b : RatFunc k}
local notation "F" => RatFunc k
local notation "G" => Gal(SeparableClosure F/F)
local notation "W" => shortModel a b
variable {z : cocycles Gal(SeparableClosure (RatFunc k)/RatFunc k)
  (Points (shortModel a b) (SeparableClosure (RatFunc k)))}
variable {t : TorsorCoordinates (shortModel a b) z}

/-- Every global and local lift at the level of H² can be realized by
continuous representatives satisfying the divisor equality on the nose. -/
theorem exists_cochainLift_of_isLift (l : Localizations (a:=a) (b:=b) t)
    (r : ReciprocityData k) (y : shaGroup a b) {f c}
    (lift : (l.diagram r).IsLift (functionBoundary t (-y.val)) f c) :
    Nonempty (CochainLift l.toRows z y c) := by
  let u := -(representative a b y)
  have represents : QuotientAddGroup.mk' _ u = -y.val :=
    (map_neg _ _).trans (congrArg Neg.neg (representative_spec a b y))
  have principal : t.functions.principalHTwo f = functionBoundary t (QuotientAddGroup.mk' _ u) :=
    lift.1.trans (congrArg (functionBoundary t) represents.symm)
  obtain ⟨p⟩ := exists_principalCochainLift t u f principal
  refine ⟨⟨u,represents,p.divisors,p.projects,p.functions,p.divisor_eq,?_⟩⟩
  intro v
  exact (lift.2 v).trans (congrArg (Brauer.FunctionTransportAlong.onHTwo (l.transport v)) p.function_class.symm)

variable [CharP k 3]
/-- The lifts required by the cochain formula exist exactly when every
Sha class has its Picard boundary in the domain of the Brauer diagram. -/
theorem hasLifts_iff_boundary_mem_domain (ha : a ≠ 0) (r : ReciprocityData k)
    (x : shaGroup a b) : HasLifts ha x ↔ ∀ y : shaGroup a b,
      functionBoundary (shortTorsorCoordinates a b ha (representative a b x)) (-y.val) ∈
        ((canonicalLocalizations ha x).diagram r).domain := by
  constructor
  · intro h y
    obtain ⟨c,⟨lift⟩⟩ := h y
    exact ⟨_,c,CochainLift.isLift (l:=canonicalLocalizations ha x) lift r⟩
  · intro h y
    obtain ⟨f,c,lift⟩ := h y
    exact ⟨c,exists_cochainLift_of_isLift (canonicalLocalizations ha x) r y lift⟩

end
end Fpt.PoonenStoll.HomogeneousSpace
