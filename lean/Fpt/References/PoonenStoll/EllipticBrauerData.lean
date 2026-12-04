import Fpt.References.PoonenStoll.BrauerEvaluation
import Fpt.References.PoonenStoll.BrauerScalars
import Fpt.Section03.CharThree.ArithmeticCohomology

/-! Brauer invariants for the completions of the rational function field,
their reciprocity relation and cocycle representatives for the project's Sha. -/

namespace Fpt.PoonenStoll.HomogeneousSpace
noncomputable section
open Fpt.CharThree Fpt.Kummer Fpt.EllipticGalois Fpt.CompletedPlace
open scoped DirectSum
attribute [local instance] Classical.decEq

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

abbrev QModZ := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)
variable (k : Type) [Field k]
local notation "F" => RatFunc k
local notation "Fs" => SeparableClosure F
local notation "G" => Gal(Fs/F)

/-- Finite support of global restrictions and reciprocity for the local invariants. -/
structure InvariantData {V C : Type*} [AddCommGroup C] (Cv : V → Type*)
    [∀ v, AddCommGroup (Cv v)] (restriction : ∀ v, C →+ Cv v) where
  localize : C →+ ⨁ v, Cv v
  localize_apply (x : C) (v : V) : localize x v = restriction v x
  invariant (v : V) : Cv v →+ QModZ
  reciprocity (x : C) : DirectSum.toAddMonoid invariant (localize x) = 0

/-- Sum of the invariants of a finitely supported family. -/
def InvariantData.total {V C : Type*} [AddCommGroup C] {Cv : V → Type*}
    [∀ v, AddCommGroup (Cv v)] {restriction : ∀ v, C →+ Cv v}
    (r : InvariantData Cv restriction) : (⨁ v, Cv v) →+ QModZ :=
  DirectSum.toAddMonoid r.invariant

/-- Local components of a Brauer class for the actual completions of k(T). -/
abbrev ReciprocityData := InvariantData (fun v : Place k => Brauer.Group (FieldAt v))
  (fun v => Brauer.restriction (inclusion v))

variable {k}
variable (a b : RatFunc k)
local notation "E" => shortModel a b
local notation "Z" => cocycles G (Points E Fs)

/-- A cocycle defining the locally trivial torsor of a class. -/
def representative (x : shaGroup a b) : Z :=
  (QuotientAddGroup.mk'_surjective (geometricCoboundary E).range x.val).choose

theorem representative_spec (x : shaGroup a b) :
    QuotientAddGroup.mk' _ (representative a b x) = x.val :=
  (QuotientAddGroup.mk'_surjective (geometricCoboundary E).range x.val).choose_spec

end
end Fpt.PoonenStoll.HomogeneousSpace
