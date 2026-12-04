import Fpt.References.MilneCasselsTate.RootPlaceEmbeddings
import Fpt.References.MilneLocalEuler.ShapiroGalois
import Fpt.Section03.General.PlaceRestriction

/-! Distinct local Galois orbits inside a single global orbit require
distinct places of the stabilizer field over the given place. -/
namespace Fpt.MilneCasselsTate
open Fpt.CompletedPlace MulAction
open scoped AlgebraicCurve.Place
noncomputable section
attribute [local instance] Classical.decEq

variable {k K X J : Type} [Field k] [Field K] [Algebra k K]
    [AlgebraicCurve.HasPrincipalDivisors k K]
local notation "G" => Gal(SeparableClosure K/K)
variable [MulAction Gal(SeparableClosure K/K) X] (r : X)
local notation "H" => stabilizer G r
local notation "L" => IntermediateField.fixedField H

theorem local_orbits_card_le_places (ho : IsOpen (H : Set G)) [Algebra k L] [IsScalarTower k K L]
    [FiniteDimensional K L] [AlgebraicCurve.HasPrincipalDivisors k L]
    (v : AlgebraicCurve.Place k K) (g : J → G)
    (distinct : ∀ t u (s : Gal(SeparableClosure v.adicCompletion/v.adicCompletion)),
      fieldRestriction (algebraMap K v.adicCompletion) s • (g t • r) = g u • r → t = u) :
    Nat.card J ≤ Nat.card (v.fiber L) := by
  let B := v.adicCompletion
  let D := SeparableClosure B
  let i := algebraMap K B
  letI : Algebra K D := ((algebraMap B D).comp i).toAlgebra
  haveI : IsScalarTower K B D := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨j, hj⟩ := fieldRestriction_embedding i
  let emb (t : J) : L →ₐ[K] D := j.comp ((g t).toAlgHom.comp (L).val)
  apply embedding_family_card_le_fiber v emb
  intro t u s hs
  let h := (g u)⁻¹ * fieldRestriction i s * g t
  have fixes : h ∈ (L).fixingSubgroup := by
    apply (IntermediateField.mem_fixingSubgroup_iff L h).mpr
    intro x hx
    have eq : fieldRestriction i s (g t x) = g u x :=
      j.injective ((hj s _).trans (hs ⟨x, hx⟩))
    change (g u).symm (fieldRestriction i s (g t x)) = x
    rw [eq, AlgEquiv.symm_apply_apply]
  have closed : (L).fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField
    (⟨H, (H).isClosed_of_isOpen ho⟩ : ClosedSubgroup G)
  have member : h ∈ H := by rwa [closed] at fixes
  have eq : fieldRestriction i s • (g t • r) = g u • r := by
    have hr : h • r = r := member
    simpa [h, mul_smul] using congrArg (fun x => g u • x) hr
  exact distinct t u s eq

end
end Fpt.MilneCasselsTate
