import Fpt.References.BrauerReciprocity.ConstantRoots
import Fpt.References.BrauerReciprocity.EmbeddedStages
import Fpt.References.BrauerReciprocity.LocalResidueCard
import TauCeti.NumberTheory.LocalField.Unramified.Existence

/-! At a degree-`d` point of the projective line, a degree-`n` constant
extension embeds in the degree-`n` unramified extension of the completion.
The local arithmetic Frobenius then restricts to the `d`-th power of the
arithmetic Frobenius of the constants. -/
namespace Fpt.BrauerReciprocity
open Fpt.CompletedPlace Fpt.MilneTate Fpt.MilneTate.BrauerLocal Fpt.MilneTate.BrauerStage
open FunctionField IntermediateField Polynomial TauCeti ValuativeRel
noncomputable section
variable {k : Type} [Field k] [Finite k] (p : Place k)
local instance : ValuativeRel (FieldAt p) := placeValuativeRel p
local instance : IsNonarchimedeanLocalField (FieldAt p) := placeIsLocalField p

/-- The local unramified layer, viewed as a finite Galois stage. -/
abbrev unramifiedPlaceStage (n : ℕ) : Stage (FieldAt p) where
  toIntermediateField := unramifiedExtension (FieldAt p) (SeparableClosure (FieldAt p)) n

variable (n : ℕ)

private theorem fixed_by_local_residue_power {M : Type*} [Monoid M] {x : M}
    (hx : x ^ (Nat.card (algebraicClosure k (RatFunc k)) ^ n) = x) :
    x ^ (Nat.card 𝓀[FieldAt p] ^ n) = x := by
  rw [card_rational_constants] at hx
  have h : Function.IsFixedPt (· ^ (Nat.card k ^ n)) x := hx
  have hi := h.iterate (curvePlace k p).deg
  rwa [pow_iterate, Function.IsFixedPt, ← pow_mul, Nat.mul_comm n, pow_mul,
    ← place_residueField_card] at hi

namespace PlaceStage
scoped instance : ValuativeRel (unramifiedPlaceStage p n) :=
  algebraicExtensionValuativeRel (FieldAt p) (unramifiedPlaceStage p n)
scoped instance : TopologicalSpace (unramifiedPlaceStage p n) :=
  algebraicExtensionNormedFieldTopology (FieldAt p) (unramifiedPlaceStage p n)
scoped instance : IsNonarchimedeanLocalField (unramifiedPlaceStage p n) :=
  finiteExtension_isNonarchimedeanLocalField (FieldAt p) (unramifiedPlaceStage p n)
scoped instance : ValuativeExtension (FieldAt p) (unramifiedPlaceStage p n) :=
  algebraicExtension_valuativeExtension (FieldAt p) (unramifiedPlaceStage p n)

variable [NeZero n]
scoped instance : IsUnramified (FieldAt p) (unramifiedPlaceStage p n) :=
  isUnramified_unramifiedExtension (NeZero.ne n)
end PlaceStage

open scoped PlaceStage
variable [NeZero n]

/-- The arithmetic Frobenius on the unramified stage with its spectral norm. -/
def placeStageFrobenius : Gal(unramifiedPlaceStage p n/FieldAt p) :=
  frobeniusAlgEquiv (K := FieldAt p) (L := unramifiedPlaceStage p n)

variable [A : Algebra (RatFunc k) (FieldAt p)]
  [B : Algebra (RatFunc k) (SeparableClosure (FieldAt p))]
  [@IsScalarTower (RatFunc k) (FieldAt p) (SeparableClosure (FieldAt p)) A.toSMul
    (Algebra.toSMul : SMul (FieldAt p) (SeparableClosure (FieldAt p))) B.toSMul]
  (j : SeparableClosure (RatFunc k) →ₐ[RatFunc k] SeparableClosure (FieldAt p))

theorem constantStage_le_unramifiedPlaceStage :
    (fullConstantDegreeStage k (RatFunc k) (SeparableClosure (RatFunc k)) n).toIntermediateField.map j ≤
      (unramifiedPlaceStage p n).toIntermediateField.restrictScalars (RatFunc k) := by
  apply constantStage_mapsTo_of_roots k (RatFunc k) n j
  intro x hx
  apply rootSet_subset_unramifiedExtension (FieldAt p) (SeparableClosure (FieldAt p)) n
  rw [Polynomial.mem_rootSet_of_injective (algebraMap (FieldAt p) _).injective
    (FiniteField.X_pow_card_pow_sub_X_ne_zero _ (NeZero.ne n) Finite.one_lt_card),
    map_sub, map_pow, aeval_X, sub_eq_zero]
  exact fixed_by_local_residue_power p n hx

theorem restrict_placeStageFrobenius :
    stageRestriction j _ (unramifiedPlaceStage p n) (constantStage_le_unramifiedPlaceStage p n j)
        (placeStageFrobenius p n) =
      fullConstantDegreeFrobenius k (RatFunc k) (SeparableClosure (RatFunc k)) n ^
        (curvePlace k p).deg := by
  apply eq_frobenius_pow_of_action_on_roots k (RatFunc k) n
  intro x hx
  let e := embeddedStage j _ (unramifiedPlaceStage p n) (constantStage_le_unramifiedPlaceStage p n j)
  apply e.injective
  change embeddedStage j _ _ _ _ = _
  rw [stageRestriction_apply, map_pow, card_rational_constants, ← place_residueField_card]
  apply frobeniusAlgEquiv_apply_of_pow_natCard_pow_eq_self (NeZero.ne n)
  exact (map_pow e _ _).symm.trans (congrArg e (fixed_by_local_residue_power p n hx))

end
end Fpt.BrauerReciprocity
