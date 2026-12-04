import Fpt.References.PoonenStoll.EllipticBrauerData

/-! Assemble local invariant maps into the reciprocity datum used by
Poonen–Stoll. A finite set controlling the invariant values suffices
when the local invariants are injective. -/
namespace Fpt.BrauerReciprocity
open Fpt.PoonenStoll.HomogeneousSpace
open scoped DirectSum
noncomputable section
variable {V C : Type*} [AddCommGroup C] {Cv : V → Type*} [∀ v, AddCommGroup (Cv v)]
  (restriction : ∀ v, C →+ Cv v) (inv : ∀ v, Cv v →+ QModZ)

theorem exists_invariantData_of_finite_sum (inj : ∀ v, Function.Injective (inv v))
    (hs : ∀ x : C, ∃ s : Finset V,
      (∀ v ∉ s, inv v (restriction v x) = 0) ∧ ∑ v ∈ s, inv v (restriction v x) = 0) :
    ∃ r : InvariantData Cv restriction, r.invariant = inv := by
  classical
  let loc (x : C) : ⨁ v, Cv v := ∑ v ∈ (hs x).choose, DirectSum.of Cv v (restriction v x)
  have eval (x : C) (v : V) : loc x v = restriction v x := by
    dsimp only [loc]
    rw [DirectSum.sum_apply]
    rw [Finset.sum_eq_single v]
    · exact DirectSum.of_eq_same _ _
    · intro w _ hw
      exact DirectSum.of_eq_of_ne _ _ _ hw.symm
    · intro h
      rw [DirectSum.of_eq_same]
      exact inj v (((hs x).choose_spec.1 v h).trans (map_zero _).symm)
  let map : C →+ ⨁ v, Cv v :=
    { toFun := loc
      map_zero' := DFinsupp.ext (fun v => (eval 0 v).trans (map_zero _))
      map_add' := fun x y => DFinsupp.ext (fun v => by
        change loc (x+y) v = loc x v + loc y v
        rw [eval,eval,eval,map_add]) }
  refine ⟨{ localize := map, localize_apply := eval, invariant := inv, reciprocity := ?_ },rfl⟩
  intro x
  change DirectSum.toAddMonoid inv (∑ v ∈ (hs x).choose, DirectSum.of Cv v (restriction v x)) = 0
  simpa only [map_sum,DirectSum.toAddMonoid_of] using (hs x).choose_spec.2

end
end Fpt.BrauerReciprocity
