import Fpt.References.PoonenStoll.CanonicalRows
import Fpt.References.PoonenStoll.CochainEvaluation
import Fpt.References.PoonenStoll.CompletedConstants
import Fpt.References.PoonenStoll.ShortTorsorCoordinates

/-! The homogeneous-space value in §3.3, computed on the actual global and
local torsors. Its arithmetic inputs are the local invariants, reciprocity
and existence of the global and finitely supported local lifts. -/

namespace Fpt.PoonenStoll.HomogeneousSpace
noncomputable section
open Fpt.CharThree Fpt.CompletedPlace
open scoped DirectSum
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
variable {k : Type} [Field k] [CharP k 3] {a b : RatFunc k} (ha : a ≠ 0)

/-- Every arrow in the global/local diagram is induced by the torsor action
or the extension of function fields at the given place. -/
def canonicalLocalizations (x : shaGroup a b) :
    Localizations (a := a) (b := b) (shortTorsorCoordinates a b ha (representative a b x)) where
  localModel := completedFunctions a b ha x
  transport := canonicalTransport ha x
  injective := completed_constants_injective a b ha x

abbrev HasLifts (x : shaGroup a b) :=
  ∀ y : shaGroup a b, ∃ c, Nonempty (CochainLift (canonicalRows ha x) (representative a b x) y c)

/-- For a fixed first argument the sum of local invariants is a homomorphism
in the second argument. It is independent of all choices of admissible lifts. -/
def canonicalRow (r : ReciprocityData k) (x : shaGroup a b) (lifts : HasLifts ha x) :
    ↥(shaGroup a b) →+ QModZ :=
  ((canonicalLocalizations ha x).evaluationOfCochains r lifts).row

theorem canonicalRow_eq_sum (r : ReciprocityData k) (x y : shaGroup a b)
    (lifts : HasLifts ha x) {c : ⨁ v : Place k, Brauer.Group (FieldAt v)}
    (h : CochainLift (canonicalRows ha x) (representative a b x) y c) :
    canonicalRow ha r x lifts y = r.total c :=
  ((canonicalLocalizations ha x).evaluationOfCochains r lifts).row_eq_of_cochains y h

theorem canonicalRow_self (r : ReciprocityData k) (x : shaGroup a b) (lifts : HasLifts ha x) :
    canonicalRow ha r x lifts x = 0 :=
  (canonicalRow_eq_sum ha r x x lifts
    (diagonalLift (canonicalRows ha x) _ x (representative_spec a b x))).trans (map_zero _)

end
end Fpt.PoonenStoll.HomogeneousSpace
