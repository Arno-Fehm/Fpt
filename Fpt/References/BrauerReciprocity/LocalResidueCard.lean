import Fpt.References.BrauerReciprocity.LocalInfinity
import Fpt.References.MilneTate.FunctionFieldPlaces
import Fpt.References.MilneTate.BrauerLocal.PlaceValuation
import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
import Mathlib.FieldTheory.Finiteness

/-! The residue cardinal in the local Frobenius is the size of the constant
field raised to the degree in the divisor of the corresponding closed point. -/
namespace Fpt.BrauerReciprocity
open Fpt.CompletedPlace Fpt.MilneTate Fpt.MilneTate.BrauerLocal AlgebraicCurve IsLocalRing
open scoped ValuativeRel
noncomputable section
attribute [local instance] Classical.decEq
variable {k : Type} [Field k] [Finite k]

theorem place_residue_card (p : Fpt.Place k) :
    Nat.card (ResidueField (integers (FieldAt p))) = Nat.card k ^ (curvePlace k p).deg := by
  cases p with
  | none =>
    change _ = Nat.card k ^ (RationalFunctionField.placeInfty k).deg
    rw [RationalFunctionField.deg_placeInfty,pow_one]
    exact Nat.card_congr (infinityResidueEquiv k).symm.toEquiv
  | some w =>
    let f := RationalFunctionField.residueFieldEquivOfHeightOneSpectrum k w
    let e := (residueEquiv w).symm.trans f.toRingEquiv
    let C := (curvePlace k (some w)).ResidueField
    let : Finite (ResidueField (integers (FieldAt (some w : Fpt.Place k)))) := finite_completed_residue w
    let : Finite C := Finite.of_equiv _ e.toEquiv
    let : FiniteDimensional k C := Module.Finite.of_finite
    exact (Nat.card_congr e.toEquiv).trans (Module.natCard_eq_pow_finrank (K:=k) (V:=C))

private theorem residue_card_congr {F : Type*} [Field F] {R S : Subring F}
    [IsLocalRing R] [IsLocalRing S] (eq : R=S) : Nat.card (ResidueField R) = Nat.card (ResidueField S) := by
  subst S
  rfl

/-- The same formula in the canonical valuative coordinates used by local
class field theory. -/
theorem place_residueField_card (p : Fpt.Place k) :
    letI := placeValuativeRel p
    Nat.card 𝓀[FieldAt p] = Nat.card k ^ (curvePlace k p).deg := by
  let K := FieldAt p
  let v : Valuation K Γ := Valued.v
  letI := placeValuativeRel p
  letI : v.Compatible := .ofValuation v
  have eq : 𝒪[K] = v.integer := by
    ext t
    exact (ValuativeRel.isEquiv (ValuativeRel.valuation K) v).le_one_iff_le_one
  exact (residue_card_congr eq).trans (place_residue_card p)

end
end Fpt.BrauerReciprocity
