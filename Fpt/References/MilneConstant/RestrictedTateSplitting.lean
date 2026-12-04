import Fpt.References.MilneConstant.Restriction
namespace Fpt.MilneConstant
noncomputable section
open CharThree
attribute [local instance] Classical.decEq
variable {k : Type} [Field k] [CharP k 3]
local notation "F" => RatFunc k

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000

/-- On some finite Galois field where the curve becomes constant, the
restricted two-primary classes have trivial two-adic Tate module. -/
def HasPrimaryTateSplitting (a b : F) : Prop :=
  ∃ L : FiniteGaloisIntermediateField F (SeparableClosure F),
    (∃ C : WeierstrassCurve.VariableChange L,
      C • (shortModel a b).map (algebraMap F L) = constantModel L) ∧
    Subsingleton (AddCommGroup.tateModule 2 (primaryRestriction a b L).range)

/-- This splitting-field condition is equivalent to finiteness of the
two-primary part downstairs. With finite Selmer group it is independent
of the choice of trivialization. -/
theorem hasPrimaryTateSplitting_iff (a b : F) (ha : a ≠ 0) [Finite (selmerGroup a b ha)] :
    HasPrimaryTateSplitting a b ↔ Finite (primarySha a b) := by
  constructor
  · rintro ⟨L,_,h⟩
    exact (finite_primarySha_iff_subsingleton_restricted_tate a b ha L).mpr h
  · intro h
    obtain ⟨L,C,hC⟩ := finite_galois_constant_model a b ha
    exact ⟨L,⟨C,hC⟩,(finite_primarySha_iff_subsingleton_restricted_tate a b ha L).mp h⟩


end
end Fpt.MilneConstant
