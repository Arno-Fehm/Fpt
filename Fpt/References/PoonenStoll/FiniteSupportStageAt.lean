
import Fpt.References.BrauerReciprocity.LocalConstantRoots


/-! At almost every place the image of a prescribed finite Galois stage of
the rational function field lies in a finite unramified layer of its
completion, for every choice of prolongation. -/
namespace Fpt.PoonenStoll
open Fpt.MilneTate.BrauerLocal Fpt.MilneTate.BrauerStage Fpt.BrauerReciprocity
open Fpt.CompletedPlace ValuativeRel TauCeti
noncomputable section
set_option maxHeartbeats 1500000
variable {k : Type} [Field k] [Finite k]

def StageUnramifiedAt (E : Stage (RatFunc k)) (p : Place k) : Prop := by
  letI A := (inclusion p).toAlgebra
  letI B : Algebra (RatFunc k) (SeparableClosure (FieldAt p)) :=
    ((algebraMap (FieldAt p) (SeparableClosure (FieldAt p))).comp (inclusion p)).toAlgebra
  let tower : @IsScalarTower (RatFunc k) (FieldAt p) (SeparableClosure (FieldAt p))
      A.toSMul (Algebra.toSMul : SMul (FieldAt p) _) B.toSMul := IsScalarTower.of_algebraMap_eq' rfl
  exact ∀ j : SeparableClosure (RatFunc k) →ₐ[RatFunc k] SeparableClosure (FieldAt p),
    ∃ n : ℕ, n ≠ 0 ∧ E.toIntermediateField.map j ≤
      (unramifiedPlaceStage p n).toIntermediateField.restrictScalars (RatFunc k)

end
end Fpt.PoonenStoll
