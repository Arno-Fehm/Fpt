import Fpt.References.MilneConstant.LocalUpstairsKernels

/-! Restriction carries every locally trivial class to the intersection of
all the local kernels over the splitting field. -/
namespace Fpt.MilneConstant
open Fpt.CompletedPlace Fpt.EllipticGalois Fpt.Kummer Fpt.CharThree
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
variable {k : Type} [Field k]
variable {L : FiniteGaloisIntermediateField (RatFunc k) (SeparableClosure (RatFunc k))}
  [Algebra k L] {w : AlgebraicCurve.Place k L}
  (j : Prolongation L w) (W : WeierstrassCurve (RatFunc k))
variable [IsScalarTower k (RatFunc k) L]
/-- A locally trivial class at the base place remains trivial at this place. -/
abbrev upstairsLocalisation_restrict_eq_zero :=
  squareLocalisation_zero (K:=RatFunc k) (A:=FieldAt (basePlace w)) (D:=w.adicCompletion)
    (L:=L) (v:=completionInclusion w) j.embedding W (inclusion (basePlace w))
    (completionExtension w) (completionExtension_inclusion w)

theorem shaRestrictionImage_le_locallyTrivialUpstairs [CharP k 3] (a b : RatFunc k)
    (E : FiniteGaloisIntermediateField (RatFunc k) (SeparableClosure (RatFunc k)))
    [Algebra k E] [IsScalarTower k (RatFunc k) E] :
    shaRestrictionImage a b E ≤ locallyTrivialUpstairs a b E := by
  apply AddSubgroup.map_le_iff_le_comap.mpr
  intro x hx
  exact AddSubgroup.mem_iInf.mpr fun w => AddSubgroup.mem_iInf.mpr fun j =>
    upstairsLocalisation_restrict_eq_zero (L:=E) (w:=w) j (shortModel a b) x
      (AddSubgroup.mem_iInf.mp hx (basePlace w))

end
end Fpt.MilneConstant
