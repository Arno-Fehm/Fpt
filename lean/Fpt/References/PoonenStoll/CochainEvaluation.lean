import Fpt.References.PoonenStoll.BoundaryOnFunctions
import Fpt.References.PoonenStoll.CochainFormula
import Fpt.References.PoonenStoll.EllipticEvaluation

/-! Agreement of the divisor-and-function cochain formula with the
well-defined evaluation on the Brauer diagram for the same torsor. -/

namespace Fpt.PoonenStoll.HomogeneousSpace
noncomputable section
open Fpt.CharThree Fpt.Kummer Fpt.EllipticGalois Fpt.CompletedPlace
open scoped DirectSum
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
variable {k : Type} [Field k] {a b : RatFunc k}
variable {z : cocycles Gal(SeparableClosure (RatFunc k)/RatFunc k)
  (Points (shortModel a b) (SeparableClosure (RatFunc k)))}
variable {t : TorsorCoordinates (shortModel a b) z}

def Localizations.toRows (l : Localizations (a := a) (b := b) t) : FunctionRows a b where
  functions := t.functions
  localFunctions := l.localModel
  transport := l.transport

/-- Every cochain computation for the chosen geometric trivialization gives
an admissible pair of lifts in the same arithmetic diagram. -/
theorem CochainLift.isLift {l : Localizations (a := a) (b := b) t} {y : shaGroup a b}
    {c : ⨁ v : Place k, Brauer.Group (FieldAt v)} (h : CochainLift l.toRows z y c)
    (r : ReciprocityData k) :
    (l.diagram r).IsLift (functionBoundary t (-y.val)) (QuotientAddGroup.mk' _ h.functions) c := by
  refine ⟨?_, h.localizes⟩
  exact (functionBoundary_eq_of_lift t h.second h.divisors h.projects h.functions h.divisor_eq).symm.trans
    (congrArg (functionBoundary t) h.represents)

/-- The value of the row agrees with the finite invariant sum calculated from
any compatible cochain representatives of the second argument. -/
theorem TorsorEvaluation.row_eq_of_cochains {r : ReciprocityData k}
    (e : TorsorEvaluation (a := a) (b := b) r z) (y : shaGroup a b)
    {c : ⨁ v : Place k, Brauer.Group (FieldAt v)} (h : CochainLift e.places.toRows z y c) :
    e.row y = r.total c :=
  e.row_eq_sum y (h.isLift r)

/-- Existence of the local/global lifts for each second argument suffices
to construct the well-defined homomorphism in that variable. -/
def Localizations.evaluationOfCochains (l : Localizations (a := a) (b := b) t)
    (r : ReciprocityData k) (lifts : ∀ y : shaGroup a b, ∃ c, Nonempty (CochainLift l.toRows z y c)) :
    TorsorEvaluation (a := a) (b := b) r z where
  coordinates := t
  places := l
  liftable y := by
    obtain ⟨c, ⟨h⟩⟩ := lifts y
    exact ⟨_, c, h.isLift r⟩

/-- Agreement with the cochain formula identifies any candidate row.
The uniqueness argument uses existence of lifts for arbitrary Sha classes. -/
theorem Localizations.row_unique (l : Localizations (a := a) (b := b) t)
    (r : ReciprocityData k) (lifts : ∀ y : shaGroup a b, ∃ c, Nonempty (CochainLift l.toRows z y c))
    (B : ↥(shaGroup a b) →+ QModZ)
    (compute : ∀ y c, CochainLift l.toRows z y c → B y = r.total c) :
    B = (l.evaluationOfCochains r lifts).row := by
  ext y
  obtain ⟨c, ⟨h⟩⟩ := lifts y
  exact (compute y c h).trans (((l.evaluationOfCochains r lifts).row_eq_of_cochains y h).symm)

end
end Fpt.PoonenStoll.HomogeneousSpace
