import Fpt.References.MilneCasselsTate.RelaxedScalarUnits
import Fpt.References.MilneTate.FunctionFieldPlaces
import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
import Nyll.AlgebraicCurves.Places.Restriction.RestrictEq
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.Curve

/-! Count the unit square classes on the union of complete fibres over a
finite set of base places, keeping the extensions distinguished. -/
namespace Fpt.MilneCasselsTate
open Fpt.MilneTate Fpt.MilneLocalEuler AlgebraicCurve
noncomputable section
attribute [local instance] Classical.decEq

variable {k : Type} {L : Type*} [Field k] [Field L] [Algebra k L] [Algebra (RatFunc k) L]
  [IsScalarTower k (RatFunc k) L] [FiniteDimensional (RatFunc k) L]

/-- Every place in the root field lying over a selected base place. -/
def rootSupport (L : Type*) [Field L] [Algebra k L] [Algebra (RatFunc k) L]
    [IsScalarTower k (RatFunc k) L] [FiniteDimensional (RatFunc k) L]
    (T : Finset (Fpt.Place k)) : Finset (AlgebraicCurve.Place k L) :=
  T.biUnion fun p => (curvePlace k p).fiberOver L

theorem rootSupport_mem_iff (T : Finset (Fpt.Place k)) (w : AlgebraicCurve.Place k L) :
    w ∈ rootSupport L T ↔ ∃ p ∈ T, w.restrict (RatFunc k) = curvePlace k p := by
  simp only [rootSupport, Finset.mem_biUnion, AlgebraicCurve.Place.mem_fiberOver]

theorem rootSupport_nonempty (T : Finset (Fpt.Place k)) (hT : T.Nonempty) :
    (rootSupport L T).Nonempty := by
  obtain ⟨p,hp⟩ := hT
  obtain ⟨w,hw⟩ := AlgebraicCurve.Place.exists_restrict_eq (M := L) (curvePlace k p)
  exact ⟨w,(rootSupport_mem_iff T w).mpr ⟨p,hp,hw⟩⟩

theorem rootSupport_card [AlgebraicCurve.HasPrincipalDivisors k L] (T : Finset (Fpt.Place k)) :
    (rootSupport L T).card = ∑ p : T, Nat.card ((curvePlace k p.val).fiber L) := by
  rw [rootSupport, Finset.card_biUnion,
    T.sum_coe_sort (fun p => Nat.card ((curvePlace k p).fiber L))]
  · apply Finset.sum_congr rfl
    intro p _
    rw [AlgebraicCurve.Place.fiber_eq_fiberOver, Nat.card_eq_fintype_card, Fintype.card_coe]
  · intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro w hp hq
    have h := ((AlgebraicCurve.Place.mem_fiberOver _).mp hp).symm.trans
      ((AlgebraicCurve.Place.mem_fiberOver _).mp hq)
    exact hpq ((curvePlace_bijective k).injective h)

theorem rootSupport_outside (T : Finset (Fpt.Place k)) (p : Fpt.Place k) (hp : p ∉ T)
    (w : AlgebraicCurve.Place k L) (hw : w ∈ rootSupport L T) :
    w.restrict (RatFunc k) ≠ curvePlace k p := by
  rintro h
  obtain ⟨q,hq,eq⟩ := (rootSupport_mem_iff T w).mp hw
  have : q = p := (curvePlace_bijective k).injective (eq.symm.trans h)
  exact hp (this ▸ hq)

end
end Fpt.MilneCasselsTate
