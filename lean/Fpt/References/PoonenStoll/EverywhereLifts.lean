import Fpt.References.PoonenStoll.GlobalUnitPoints
import Fpt.References.PoonenStoll.AngularEvaluationCriterion
import Fpt.References.PoonenStoll.ArithmeticLifts

/-! Existence of homogeneous-space lifts in characteristic three. The
same local point is used for every numerator and denominator in a given
finite collection of global functions. -/
namespace Fpt.PoonenStoll.HomogeneousSpace
open Fpt.CharThree Filter Polynomial
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
variable {k : Type} [Field k] [CharP k 3] [Finite k] {a b : RatFunc k}

theorem finite_exceptional_angular_points (ha : a ≠ 0) (x : shaGroup a b)
    (family : Finset (globalFunctions a b ha x).Functions) :
    {p | ¬ HasUnitAngularPoint ha x family p}.Finite := by
  obtain ⟨A, B, C, D, charts⟩ := global_chart_presentations ha x family
  let U (i : ↥family × Bool) := if i.2 then C i.1 else A i.1
  let V (i : ↥family × Bool) := if i.2 then D i.1 else B i.1
  have nz (i : ↥family × Bool) : U i ≠ 0 ∨ V i ≠ 0 := by
    rcases i with ⟨f, _ | _⟩
    · exact (charts f).1
    · exact (charts f).2.1
  have good := eventually_fixed_chart_units ha x U V nz
  apply (mem_cofinite (s := {p | HasUnitAngularPoint ha x family p})).mp
  filter_upwards [good] with p hp
  obtain ⟨r, t, H, fixed, unit⟩ := hp
  exact hasUnitAngularPoint_of_chart_values ha x family p A B C D (fun f => (charts f).2.2)
    H fixed (fun f => unit (f, false)) (fun f => unit (f, true))

/-- Every global lift of the boundary has finitely many nonzero local
restrictions, including the place at infinity. -/
theorem globalLift_finite_support (ha : a ≠ 0) (x y : shaGroup a b) (f)
    (hf : (globalFunctions a b ha x).principalHTwo f =
      functionBoundary (shortTorsorCoordinates a b ha (representative a b x)) (-y.val)) :
    {p : Place k | Brauer.FunctionTransportAlong.onHTwo (canonicalTransport ha x p) f ≠ 0}.Finite :=
  finite_support_of_unit_angular_points ha x y (finite_exceptional_angular_points ha x) f hf

theorem hasLifts (ha : a ≠ 0) (r : ReciprocityData k) (x : shaGroup a b) : HasLifts ha x :=
  hasLifts_of_unit_angular_points ha r x (finite_exceptional_angular_points ha x)

end
end Fpt.PoonenStoll.HomogeneousSpace
