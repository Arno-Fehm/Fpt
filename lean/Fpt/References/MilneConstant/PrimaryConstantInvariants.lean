import Fpt.References.MilneConstant.PrimaryRestrictionInvariants
import Fpt.References.MilneConstant.PrimaryRestrictionConstant

/-! Only the part of the constant Tate–Shafarevich group fixed by the
descent action of the twist can contain restrictions from the base field. -/
namespace Fpt.MilneConstant
open Fpt.CharThree Fpt.Kummer Fpt.EllipticGalois AddCommGroup
noncomputable section
attribute [local instance] Classical.decEq
variable {k : Type} [Field k] [CharP k 3]
variable (L : FiniteGaloisIntermediateField (RatFunc k) (SeparableClosure (RatFunc k)))
    [Algebra k L] [IsScalarTower k (RatFunc k) L]
variable (a b : RatFunc k) (C : WeierstrassCurve.VariableChange L)
    (constant : C • (shortModel a b).map (algebraMap (RatFunc k) L) = constantModel L)

/-- Write a class of the constant curve in the cohomology coordinates
of the original twist on the splitting field. -/
def constantShaTwistCoordinates : absoluteSha k (constantModel L) →+
    continuousHOne L.fixingSubgroup (Points (shortModel a b) (SeparableClosure (RatFunc k))) :=
  (locallyTrivialUpstairs (k := k) a b L).subtype.comp
    ((constantLocalKernelEquiv (k := k) L a b C constant).symm.toAddMonoidHom.comp
      (constantKernelEquivSha (k := k) L).symm.toAddMonoidHom)

/-- A constant-curve class is invariant for this twist if its original
cohomology coordinates are invariant under arithmetic conjugation. -/
def twistInvariantConstantSha : AddSubgroup (absoluteSha k (constantModel L)) :=
  (invariantHOne (G:=Gal(SeparableClosure (RatFunc k)/RatFunc k))
    (A:=Points (shortModel a b) (SeparableClosure (RatFunc k))) L.fixingSubgroup).comap
      (constantShaTwistCoordinates (k := k) L a b C constant)

theorem constantShaTwistCoordinates_restriction (x : (primaryRestriction (k := k) a b L).range) :
    constantShaTwistCoordinates (k := k) L a b C constant (primaryRestrictionConstantEmbedding (k := k) L a b C constant x) =
      x.val := by
  let e := constantLocalKernelEquiv (k := k) L a b C constant
  let f := constantKernelEquivSha (k := k) L
  change (e.symm (f.symm (f (e _)))).val = _
  rw [f.symm_apply_apply,e.symm_apply_apply]
  rfl

theorem primaryConstantEmbedding_mem_twistInvariant (x : (primaryRestriction (k := k) a b L).range) :
    primaryRestrictionConstantEmbedding (k := k) L a b C constant x ∈ twistInvariantConstantSha (k := k) L a b C constant := by
  change constantShaTwistCoordinates (k := k) L a b C constant _ ∈ _
  rw [constantShaTwistCoordinates_restriction]
  exact primaryRestriction_range_le_invariant (k := k) a b L x.property

/-- The arithmetic criterion used by the pole predicate follows from
vanishing on the twist-invariant subgroup of the constant Sha alone. -/
theorem hasPrimaryTateSplitting_of_twist_invariants
    (vanish : Subsingleton (tateModule 2 (twistInvariantConstantSha (k := k) L a b C constant))) :
    HasPrimaryTateSplitting a b := by
  let j := (primaryRestrictionConstantEmbedding (k := k) L a b C constant).codRestrict
    (twistInvariantConstantSha (k := k) L a b C constant) (primaryConstantEmbedding_mem_twistInvariant (k := k) L a b C constant)
  have hj : Function.Injective j := fun _ _ h =>
    primaryRestrictionConstantEmbedding_injective (k := k) L a b C constant (congrArg Subtype.val h)
  exact ⟨L,⟨C,constant⟩,subsingleton_tate_of_injective j hj vanish⟩

end
end Fpt.MilneConstant
