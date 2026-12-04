import Fpt.References.PoonenStoll.EverywhereLifts
import Fpt.References.PoonenStoll.PrimaryTorsion
import Fpt.References.MilneCasselsTate.PrimaryRadical
import Fpt.References.BrauerReciprocity.GlobalSum

/-! The global arithmetic input for the elliptic Cassels–Tate application.
Milne, Arithmetic Duality Theorems, II.5.6(a), gives the divisible radicals.
The evaluation formula is the homogeneous-space description of I.6.11 and
Poonen–Stoll §3.1; comparison with the other definitions is treated in their
§12. Here the homogeneous-space row is constructed from explicit lifts.
The invariant sum exists unconditionally. The general pairing theorems
below take skew symmetry and the two-primary radical law as hypotheses.
The marked Selmer-line application uses the separate rank-one comparison.
For the corrected
argument for the radical see Milne's ADT errata, II.5.3, and Harari–Szamuely,
Corrigenda (2009), Corollary 3.5. -/

namespace Fpt.MilneDuality
noncomputable section
open Fpt.CharThree Fpt.PoonenStoll Fpt.PoonenStoll.HomogeneousSpace
open scoped DirectSum
attribute [local instance] Classical.decEq

set_option genSizeOfSpec false
set_option genInjectivity false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000

variable {k : Type} [Field k] [Finite k] [CharP k 3] (a b : RatFunc k)

/-- Arithmetic hypotheses for a family of homomorphisms constructed by
local invariant sums. The kernel law refers to those particular homomorphisms. -/
structure GlobalPairing (S R : Type*) [AddCommGroup S] (L : S → Prop)
    (row : R → (x : S) → L x → (S →+ QModZ)) where
  reciprocity : R
  has_lifts (x : S) : L x
  add_first (x y t : S) : row reciprocity (x+y) (has_lifts (x+y)) t =
    row reciprocity x (has_lifts x) t + row reciprocity y (has_lifts y) t
  divisible_left (x : S) (h : ∀ y, row reciprocity x (has_lifts x) y = 0) (n : ℕ) :
    ∃ d : S, (2 ^ n : ℕ) • d = x

def GlobalPairing.pairing {S R : Type*} [AddCommGroup S] {L : S → Prop}
    {row : R → (x : S) → L x → (S →+ QModZ)} (d : GlobalPairing S R L row) :
    S →+ S →+ QModZ :=
  AddMonoidHom.mk' (fun x => row d.reciprocity x (d.has_lifts x))
    (fun x y => AddMonoidHom.ext (d.add_first x y))

/-- Realization on the project's Sha, with the actual twisted function fields,
the chosen embeddings of separable closures at its places, and the divisor
and invariant computation on arbitrary representatives. -/
abbrev EllipticCasselsTate (ha : a ≠ 0) :=
  GlobalPairing ↥(shaGroup a b) (ReciprocityData k)
    (HasLifts (b := b) ha) (canonicalRow ha)

omit [Finite k] in
/-- On every pair of classes, any compatible representatives compute the
same value. This follows from the construction of the row and reciprocity. -/
theorem EllipticCasselsTate.compute {ha : a ≠ 0} (d : EllipticCasselsTate a b ha)
    (x y : shaGroup a b) {c : ⨁ v : Fpt.Place k, Brauer.Group (CompletedPlace.FieldAt v)}
    (h : CochainLift (canonicalRows ha x) (representative a b x) y c) :
    d.pairing x y = d.reciprocity.total c :=
  canonicalRow_eq_sum ha d.reciprocity x y (d.has_lifts x) h

/-- A global lift and finite local constant lifts compute this value. -/
def sumRepresents (ha : a ≠ 0) (r : ReciprocityData k)
    (x y : shaGroup a b) (value : QModZ) : Prop :=
  ∃ f c, ((canonicalLocalizations ha x).diagram r).IsLift
    (functionBoundary (shortTorsorCoordinates a b ha (representative a b x)) (-y.val)) f c ∧
    value = r.total c

omit [Finite k] in
private theorem lifts_of_sumRepresents {ha : a ≠ 0} (r : ReciprocityData k)
    (x y : shaGroup a b) {value} (h : sumRepresents a b ha r x y value) :
    ∃ c, Nonempty (CochainLift (canonicalRows ha x) (representative a b x) y c) ∧ value = r.total c := by
  obtain ⟨f,c,h,hc⟩ := h
  exact ⟨c,exists_cochainLift_of_isLift (canonicalLocalizations ha x) r y (f:=f) (c:=c) h,hc⟩

/-- The normalized sum of local invariants for the torsor of x. -/
def invariantRow (ha : a ≠ 0) (x : shaGroup a b) : ↥(shaGroup a b) →+ QModZ :=
  let r := BrauerReciprocity.normalizedReciprocity k
  canonicalRow ha r x (HomogeneousSpace.hasLifts ha r x)

omit [Finite k] in
private theorem row_value {ha : a ≠ 0} (r : ReciprocityData k) (x y : shaGroup a b)
    (lifts : HasLifts ha x) (value : QModZ) (h : sumRepresents a b ha r x y value) :
    canonicalRow ha r x lifts y = value := by
  obtain ⟨c,⟨lift⟩,eq⟩ := lifts_of_sumRepresents a b (ha:=ha) r x y (value:=value) h
  exact (canonicalRow_eq_sum ha r x y lifts (c:=c) lift).trans eq.symm

theorem sumRepresents_iff (ha : a ≠ 0) (x y : shaGroup a b) (value : QModZ) :
    sumRepresents a b ha (BrauerReciprocity.normalizedReciprocity k) x y value ↔
      invariantRow a b ha x y = value := by
  let r := BrauerReciprocity.normalizedReciprocity k
  let lifts := HomogeneousSpace.hasLifts ha r x
  refine ⟨row_value a b r x y lifts value, ?_⟩
  rintro rfl
  obtain ⟨c, ⟨h⟩⟩ := lifts y
  exact ⟨_, c, CochainLift.isLift (l := canonicalLocalizations ha x) h r,
    canonicalRow_eq_sum ha r x y lifts h⟩

theorem invariantRow_self (ha : a ≠ 0) (x : shaGroup a b) : invariantRow a b ha x x = 0 :=
  canonicalRow_self ha _ x _

/-- Skew symmetry of the homogeneous-space invariant and the division
law for the radical on the two-primary part of Sha. -/
def SkewAndPrimaryRadical (ha : a ≠ 0) : Prop :=
    (∀ x y : shaGroup a b, invariantRow a b ha x y = -invariantRow a b ha y x) ∧
      (∀ u : primarySha a b, (∀ v : primarySha a b, invariantRow a b ha u.val v.val = 0) →
        ∀ n : ℕ, ∃ d : shaGroup a b, (2 ^ n : ℕ) • d = u.val)

theorem casselsTate_evaluation_and_radical (ha : a ≠ 0) (law : SkewAndPrimaryRadical a b ha) :
    ∃ B : ↥(shaGroup a b) →+ ↥(shaGroup a b) →+ QModZ,
      (∀ x y : shaGroup a b, sumRepresents a b ha (BrauerReciprocity.normalizedReciprocity k) x y (B x y)) ∧
      ∀ x : shaGroup a b, (∀ y, B x y = 0) → ∀ n : ℕ, ∃ d : shaGroup a b, (2 ^ n : ℕ) • d = x := by
  let B := pairingOfSkewRows (invariantRow a b ha) law.1
  refine ⟨B, fun x y => (sumRepresents_iff a b ha x y _).mpr rfl, ?_⟩
  exact fun x hx => radical_division_of_primary B (sha_isOfFinAddOrder a b) law.2 (x := x) hx

/-- The normalized Cassels–Tate pairing supplies the global laws for the
explicit continuous cochains used by the rest of the project. -/
theorem elliptic_casselsTate_duality (ha : a ≠ 0) (law : SkewAndPrimaryRadical a b ha) :
    Nonempty (EllipticCasselsTate a b ha) := by
  let r := BrauerReciprocity.normalizedReciprocity k
  obtain ⟨B,eval,rad⟩ := casselsTate_evaluation_and_radical a b ha law
  have lifts (x : shaGroup a b) : HasLifts ha x := HomogeneousSpace.hasLifts ha r x
  have agrees (x y : shaGroup a b) : canonicalRow ha r x (lifts x) y = B x y :=
    row_value a b (ha:=ha) r x y (lifts x) (B x y) (eval x y)
  refine ⟨⟨r,lifts,?_,?_⟩⟩
  · intro x y t
    exact (agrees (x+y) t).trans ((DFunLike.congr_fun (B.map_add x y) t).trans
      (congrArg₂ (·+·) (agrees x t) (agrees y t)).symm)
  · intro x hx n
    exact rad x (fun y => (agrees x y).symm.trans (hx y)) n

end
end Fpt.MilneDuality
