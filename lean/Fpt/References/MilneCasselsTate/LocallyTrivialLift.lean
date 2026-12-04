import Fpt.References.MilneCasselsTate
import Fpt.References.BrauerReciprocity.PrescribedInvariants

/-! The kernel of the normalized invariant sum has a description in terms of
global lifts which restrict to zero at every completion. -/
namespace Fpt.PoonenStoll.BrauerDiagram
open scoped DirectSum
variable {C F P V D : Type*} [AddCommGroup C] [AddCommGroup F] [AddCommGroup P]
  {Cv Fv : V → Type*} [∀ v, AddCommGroup (Cv v)] [∀ v, AddCommGroup (Fv v)]
  [AddCommGroup D] (d : BrauerDiagram C F P Cv Fv D)

theorem IsLift.subtractConstant {x : P} {f : F} {a : C}
    (h : d.IsLift x f (d.restrictConstant a)) : d.IsLift x (f - d.constant a) 0 := by
  have hp : d.constant a ∈ d.principal.ker := d.exact_global ▸ ⟨a, rfl⟩
  refine ⟨by rw [map_sub, h.1, AddMonoidHom.mem_ker.mp hp, sub_zero], fun v => ?_⟩
  change d.localConstant v 0 = d.restrictFunction v (f - d.constant a)
  rw [map_zero, map_sub, ← h.2 v, d.commutes, sub_self]

theorem IsLift.prescribe {x : P} {f : F} {b c : ⨁ v, Cv v} (h : d.IsLift x f b)
    {u : C} (hu : d.restrictConstant u = c - b) : ∃ g, d.IsLift x g c := by
  have hp : d.constant u ∈ d.principal.ker := d.exact_global ▸ ⟨u, rfl⟩
  have hc : d.IsLift 0 (d.constant u) (d.restrictConstant u) :=
    ⟨AddMonoidHom.mem_ker.mp hp, d.commutes u⟩
  have adjust : b + d.restrictConstant u = c := by rw [hu]; abel
  exact ⟨_, by simpa only [add_zero, adjust] using h.add d hc⟩

theorem zeroSum_of_trivialLift (total : (⨁ v, Cv v) →+ D) (x : P)
    (h : ∃ f, d.IsLift x f 0) : ∃ f c, d.IsLift x f c ∧ (0 : D) = total c :=
  let ⟨f, hf⟩ := h
  ⟨f, 0, hf, (map_zero total).symm⟩

end Fpt.PoonenStoll.BrauerDiagram

namespace Fpt.MilneDuality
open Fpt.CharThree Fpt.PoonenStoll Fpt.PoonenStoll.HomogeneousSpace
open scoped DirectSum
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
variable {k : Type} [Field k] [Finite k] [CharP k 3] (a b : RatFunc k)
local notation "R" => BrauerReciprocity.normalizedReciprocity k

private theorem value_of_trivial_lift (ha : a ≠ 0) (x y : shaGroup a b)
    (h : ∃ f, ((canonicalLocalizations ha x).diagram R).IsLift
      (functionBoundary (shortTorsorCoordinates a b ha (representative a b x)) (-y.val)) f 0) :
    invariantRow a b ha x y = 0 := by
  apply (sumRepresents_iff a b ha x y 0).mp
  exact ((canonicalLocalizations ha x).diagram R).zeroSum_of_trivialLift (R).total
    (functionBoundary (shortTorsorCoordinates a b ha (representative a b x)) (-y.val)) h

/-- A prescribed finite family computes the invariant exactly when one can
choose the global function lift with those specific local constants. -/
theorem invariantRow_eq_total_iff_prescribed_lift (ha : a ≠ 0) (x y : shaGroup a b)
    (c : ⨁ p : Fpt.Place k, Brauer.Group (CompletedPlace.FieldAt p)) :
    invariantRow a b ha x y = (R).total c ↔
      ∃ f, ((canonicalLocalizations ha x).diagram R).IsLift
        (functionBoundary (shortTorsorCoordinates a b ha (representative a b x)) (-y.val)) f c := by
  constructor
  · intro h
    obtain ⟨f, b₀, hf, he⟩ := (sumRepresents_iff a b ha x y ((R).total c)).mpr h
    obtain ⟨u, hu⟩ := (BrauerReciprocity.global_iff_sum_zero (c - b₀)).mpr
      (by rw [map_sub, he, sub_self])
    exact hf.prescribe ((canonicalLocalizations ha x).diagram R) (u := u) hu
  · rintro ⟨f, hf⟩
    exact (sumRepresents_iff a b ha x y _).mp ⟨f, c, hf, rfl⟩

theorem invariantRow_eq_zero_iff_locally_trivial_lift (ha : a ≠ 0) (x y : shaGroup a b) :
    invariantRow a b ha x y = 0 ↔
      ∃ f, ((canonicalLocalizations ha x).diagram R).IsLift
        (functionBoundary (shortTorsorCoordinates a b ha (representative a b x)) (-y.val)) f 0 := by
  constructor
  · intro h
    obtain ⟨f, c, lift, hc⟩ := (sumRepresents_iff a b ha x y 0).mpr h
    obtain ⟨u, hu⟩ := (BrauerReciprocity.global_iff_sum_zero c).mpr hc.symm
    subst c
    exact ⟨_, lift.subtractConstant _⟩
  · exact value_of_trivial_lift a b ha x y
end
end Fpt.MilneDuality
