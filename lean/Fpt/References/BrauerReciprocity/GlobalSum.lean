import Fpt.References.BrauerReciprocity.CyclicReciprocity
import Fpt.References.BrauerReciprocity.GeneratorCharacter
import Fpt.References.BrauerReciprocity.LocalCharacter
import Fpt.References.BrauerReciprocity.LocalConstantRoots
import Fpt.References.BrauerReciprocity.RestrictionAlgebra
import Fpt.References.MilneTate.BrauerLocal.TauPlaceOrder

/-! Brauer reciprocity for the rational function field over a finite
field. Tsen and finite descent give a cyclic algebra split by constants.
The invariant at a place is its weighted order divided by the degree
of the constant extension. The degree of the principal divisor is zero. -/
namespace Fpt.BrauerReciprocity
open Fpt.PoonenStoll Fpt.PoonenStoll.HomogeneousSpace Fpt.CompletedPlace
open Fpt.MilneTate Fpt.MilneTate.BrauerLocal Fpt.MilneTate.BrauerStage FunctionField TauCeti
open scoped PlaceStage
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
variable {k : Type} [Field k] [Finite k]

theorem constantClass_local_value (n : ℕ) [NeZero n] (a : (RatFunc k)ˣ) (p : Fpt.Place k) :
    placeInvariant p (Brauer.restriction (inclusion p)
      (inflation (fullConstantDegreeStage k (RatFunc k) (SeparableClosure (RatFunc k)) n)
        (constantFrobeniusClass k (RatFunc k) n (.ofMul a)))) =
        ((curvePlace k p).ord (a : RatFunc k) * ((curvePlace k p).deg : ℤ)) •
          (((1 / n : ℚ) : AddCircle (1 : ℚ))) := by
  let K := RatFunc k
  let L := FieldAt p
  letI algL : Algebra K L := (inclusion p).toAlgebra
  letI algS : Algebra K (SeparableClosure L) := closureAlgebra K L
  let : @IsScalarTower K L (SeparableClosure L) algL.toSMul
      (Algebra.toSMul : SMul L (SeparableClosure L)) algS.toSMul :=
    closureTower K L
  letI := placeValuativeRel p
  letI := placeIsLocalField p
  let E := fullConstantDegreeStage k K (SeparableClosure K) n
  let g := fullConstantDegreeFrobenius k K (SeparableClosure K) n
  letI : IsCyclic Gal(E/K) := isCyclic_fullConstantDegreeStage k K (SeparableClosure K) n
  let hg := frobenius_generates k K n
  have rank : Module.finrank K E = n := finrank_fullConstantDegreeStage k K (SeparableClosure K) n
  have size : Nat.card Gal(E/K) = n := (IsGalois.card_aut_eq_finrank K E).trans rank
  let χ := generatorCharacter g hg n size
  have hχ : χ (.ofMul g) = ((1 / Module.finrank K E : ℚ) : AddCircle (1 : ℚ)) := by
    rw [rank]
    exact generatorCharacter_apply g hg n size
  let j : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  let U := unramifiedPlaceStage p n
  have inside := constantStage_le_unramifiedPlaceStage p n j
  have h := invariant_restriction_cyclic (K:=K) (L:=L) j E g hg χ hχ U inside a
  rw [restriction_composite]
  change invariant L (Brauer.restrictionWith j (inflation E (cyclicClassAdd E g hg (.ofMul a)))) = _
  rw [h]
  change (TauCeti.normalizedValuation L (Units.map (inclusion p).toMonoidHom a)).toAdd •
    χ (.ofMul (stageRestriction j E U inside (placeStageFrobenius p n))) = _
  rw [normalizedValuation_inclusion p a,restrict_placeStageFrobenius p n j]
  exact (zsmul_character_pow g χ _ _).trans
    (congrArg (fun q : AddCircle (1 : ℚ) =>
      ((curvePlace k p).ord (a : RatFunc k) * ((curvePlace k p).deg : ℤ)) • q)
      (generatorCharacter_apply g hg n size))

private def normalizedPlaceInvariant (p : Fpt.Place k) : Brauer.Group (FieldAt p) →+ QModZ :=
  (placeInvariant p).toAddMonoidHom

private theorem exists_normalized_reciprocity :
    ∃ r : ReciprocityData k, r.invariant = normalizedPlaceInvariant (k:=k) := by
  exact reciprocity_from_constant_class_values (k:=k) normalizedPlaceInvariant
    (fun p => (placeInvariant p).injective) (fun n _ a p => constantClass_local_value n a p)

/-- The reciprocity datum used to sum the normalized local invariants. -/
def normalizedReciprocity (k : Type) [Field k] [Finite k] : ReciprocityData k :=
  (exists_normalized_reciprocity (k:=k)).choose

theorem normalizedReciprocity_invariant (p : Fpt.Place k) :
    (normalizedReciprocity k).invariant p = (placeInvariant p).toAddMonoidHom :=
  congrFun (exists_normalized_reciprocity (k:=k)).choose_spec p

theorem rational_brauer_reciprocity :
    ∃ r : ReciprocityData k, ∀ v, Function.Injective (r.invariant v) := by
  exact ⟨normalizedReciprocity k,fun v => by
    rw [normalizedReciprocity_invariant]
    exact (placeInvariant v).injective⟩

end
end Fpt.BrauerReciprocity
