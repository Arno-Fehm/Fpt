import Fpt.References.MilneConstant.LocalUpstairsKernels
import Fpt.References.MilneConstant.ModelChangeUpstairs

/-! Trivializing the elliptic curve over a finite extension embeds its
restricted Tate–Shafarevich group into the local kernel of the fixed
curve (y^2=x^3-x) over that extension. -/
namespace Fpt.MilneConstant
open WeierstrassCurve Fpt.CharThree Fpt.Kummer
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
variable {k : Type} [Field k] [CharP k 3]
local notation "F" => RatFunc k
variable (L : FiniteGaloisIntermediateField (RatFunc k) (SeparableClosure (RatFunc k)))
  [Algebra k L] [IsScalarTower k (RatFunc k) L]
variable (a b : RatFunc k) (C : VariableChange L)
  (constant : C • (shortModel a b).map (algebraMap (RatFunc k) L) = constantModel L)

include constant in
private theorem inverse_model :
    C⁻¹ • (shortModel (1:F) 0).map (algebraMap F L) = (shortModel a b).map (algebraMap F L) := by
  have eq : (shortModel (1:F) 0).map (algebraMap F L) = constantModel L := by
    rw [shortModel_map,map_one,map_zero,constantModel]
  rw [eq,← constant,inv_smul_smul]

private local instance : (shortModel (1:F) 0).IsElliptic := shortModel_elliptic one_ne_zero

/-- On H¹ of the splitting field, a trivialization identifies the two
intersections of local kernels, including at the places above infinity. -/
def constantLocalKernelEquiv :
    locallyTrivialUpstairs a b L ≃+ locallyTrivialUpstairs (1:F) 0 L := by
  let e := upstairsHOneChange (L:=L) (W:=shortModel (1:F) 0) (V:=shortModel a b)
    C⁻¹ (inverse_model L a b C constant)
  have membership (x) : x ∈ locallyTrivialUpstairs a b L ↔ e x ∈ locallyTrivialUpstairs (1:F) 0 L := by
    have eq (w : AlgebraicCurve.Place k L) (j : Prolongation L w) :=
      upstairsHOneChange_local_zero_iff (L:=L) (v:=completionInclusion w)
        (W:=shortModel (1:F) 0) (V:=shortModel a b) C⁻¹ (inverse_model L a b C constant) j.embedding x
    exact ⟨fun h => AddSubgroup.mem_iInf.mpr fun w => AddSubgroup.mem_iInf.mpr fun j =>
      (eq w j).mp (AddSubgroup.mem_iInf.mp (AddSubgroup.mem_iInf.mp h w) j),
      fun h => AddSubgroup.mem_iInf.mpr fun w => AddSubgroup.mem_iInf.mpr fun j =>
      (eq w j).mpr (AddSubgroup.mem_iInf.mp (AddSubgroup.mem_iInf.mp h w) j)⟩
  exact
    { toEquiv := e.toEquiv.subtypeEquiv membership
      map_add' := fun x y => Subtype.ext (e.map_add x.val y.val) }

end
end Fpt.MilneConstant
