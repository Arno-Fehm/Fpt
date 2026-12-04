import Fpt.References.BrauerReciprocity.LocalResidueCard
import Nyll.AlgebraicCurves.Places.Degree.FiniteSetOfDegEq

/-! Only finitely many places of the rational function field have
residue cardinality below a given bound. -/
namespace Fpt.PoonenStoll
open Fpt.CompletedPlace Fpt.MilneTate AlgebraicCurve IsLocalRing
noncomputable section
variable {k : Type} [Field k] [Finite k]

theorem finite_small_residue_places (B : ℕ) :
    {v : Fpt.Place k | Nat.card (ResidueField (integers (FieldAt v))) < B}.Finite := by
  have h (d : ℕ) : {v : Fpt.Place k | (curvePlace k v).deg = d}.Finite :=
    (AlgebraicCurves.Places.Proofs.Place_finite_setOf_deg_eq.AlgebraicCurve.Place.FiniteSetOfDegEqAux.finite_setOf_ratFunc_place_deg_eq
      k d).preimage (curvePlaceEquiv k).injective.injOn
  apply (Set.Finite.biUnion (Finset.range B).finite_toSet (fun d _ => h d)).subset
  intro v hv
  change Nat.card (ResidueField (integers (FieldAt v))) < B at hv
  rw [Fpt.BrauerReciprocity.place_residue_card] at hv
  let d := (curvePlace k v).deg
  have le : 2^d ≤ Nat.card k ^ d := Nat.pow_le_pow_left (Finite.one_lt_card (α:=k)) d
  have small : d < B := (d.lt_two_pow_self.trans_le le).trans hv
  exact Set.mem_iUnion.mpr ⟨d,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr small,rfl⟩⟩

end
end Fpt.PoonenStoll
