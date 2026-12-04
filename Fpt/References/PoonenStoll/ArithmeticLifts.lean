import Fpt.References.PoonenStoll.GlobalFunctionLift
import Fpt.References.PoonenStoll.LocalConstantLift
import Fpt.References.PoonenStoll.CochainLiftExistence
import Fpt.References.BrauerReciprocity.ScalarHThree
import Fpt.References.PoonenStoll.FiniteSupport
import Fpt.References.PoonenStoll.FiniteSupportChoice

/-! Global H³ vanishing and finite support suffice to construct the
homogeneous-space lifts at every pair of locally trivial classes. -/
namespace Fpt.PoonenStoll.HomogeneousSpace
noncomputable section
open Fpt.CharThree Fpt.Kummer Fpt.EllipticGalois Fpt.CompletedPlace
open _root_.ContinuousCohomology _root_.TauCeti.ContinuousCohomology
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
variable {k : Type} [Field k] [CharP k 3] {a b : RatFunc k}

/-- Local solubility supplies the scalar classes. Finite support permits
assembling them in the direct sum used by the invariant formula. -/
theorem hasLifts_of_finitely_supported_global_lifts (ha : a ≠ 0) (r : ReciprocityData k)
    (x : shaGroup a b)
    (lifts : ∀ y : shaGroup a b, ∃ f,
      (globalFunctions a b ha x).principalHTwo f =
        functionBoundary (shortTorsorCoordinates a b ha (representative a b x)) (-y.val) ∧
      {v : Place k | Brauer.FunctionTransportAlong.onHTwo (canonicalTransport ha x v) f ≠ 0}.Finite) :
    HasLifts ha x := by
  apply (hasLifts_iff_boundary_mem_domain ha r x).mpr
  intro y
  obtain ⟨f,hf,finite⟩ := lifts y
  let d := (canonicalLocalizations ha x).diagram r
  have local_scalar (v : Place k) : d.restrictFunction v f ∈ (d.localConstant v).range :=
    globalLift_local_constant ha x y hf v
  have h := d.mem_domain_of_local_lifts f local_scalar finite
  exact hf ▸ h

theorem hasLifts_of_scalarHThree_of_finite_support (ha : a ≠ 0) (r : ReciprocityData k)
    (x : shaGroup a b)
    [Subsingleton (continuousCohomology 3 (TauCeti.ofDiscreteModule ℤ
      Gal(SeparableClosure (RatFunc k)/RatFunc k) (Brauer.Scalars (RatFunc k))))]
    (finite : ∀ (y : shaGroup a b) f,
      (globalFunctions a b ha x).principalHTwo f =
        functionBoundary (shortTorsorCoordinates a b ha (representative a b x)) (-y.val) →
      {v : Place k | Brauer.FunctionTransportAlong.onHTwo (canonicalTransport ha x v) f ≠ 0}.Finite) :
    HasLifts ha x := by
  apply hasLifts_of_finitely_supported_global_lifts ha r x
  intro y
  have preimage := (globalFunctions a b ha x).principalHTwo_surjective_of_scalarHThree
    (functionBoundary (shortTorsorCoordinates a b ha (representative a b x)) (-y.val))
  exact ⟨preimage.choose,preimage.choose_spec,finite y preimage.choose preimage.choose_spec⟩

/-- Every Picard boundary of a Sha class has a global lift whose
localizations are all scalar. -/
theorem global_scalar_lifts [Finite k] (ha : a ≠ 0) (x y : shaGroup a b) :
    ∃ f, (globalFunctions a b ha x).principalHTwo f =
      functionBoundary (shortTorsorCoordinates a b ha (representative a b x)) (-y.val) ∧
      ∀ v : Place k, Brauer.FunctionTransportAlong.onHTwo (canonicalTransport ha x v) f ∈
        (completedFunctions a b ha x v).constantHTwo.range := by
  letI := Fpt.BrauerReciprocity.scalar_hThree_ratFunc k
  have preimage := (globalFunctions a b ha x).principalHTwo_surjective_of_scalarHThree
    (functionBoundary (shortTorsorCoordinates a b ha (representative a b x)) (-y.val))
  exact ⟨preimage.choose,preimage.choose_spec,globalLift_local_constant ha x y preimage.choose_spec⟩

/-- Finite support is the only remaining condition for the existence of
the representatives used by the homogeneous-space invariant sum. -/
theorem hasLifts_of_finite_support [Finite k] (ha : a ≠ 0) (r : ReciprocityData k) (x : shaGroup a b)
    (finite : ∀ (y : shaGroup a b) f,
      (globalFunctions a b ha x).principalHTwo f =
        functionBoundary (shortTorsorCoordinates a b ha (representative a b x)) (-y.val) →
      {v : Place k | Brauer.FunctionTransportAlong.onHTwo (canonicalTransport ha x v) f ≠ 0}.Finite) :
    HasLifts ha x := by
  letI := Fpt.BrauerReciprocity.scalar_hThree_ratFunc k
  exact hasLifts_of_scalarHThree_of_finite_support ha r x finite

theorem hasLifts_of_unit_angular_points [Finite k] (ha : a ≠ 0) (r : ReciprocityData k)
    (x : shaGroup a b)
    (points : ∀ A : Finset (globalFunctions a b ha x).Functions,
      {p | ¬ HasUnitAngularPoint ha x A p}.Finite) : HasLifts ha x :=
  hasLifts_of_finite_support ha r x fun y f hf =>
    finite_support_of_unit_angular_points ha x y points f hf

end
end Fpt.PoonenStoll.HomogeneousSpace
