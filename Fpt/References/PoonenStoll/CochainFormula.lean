import Fpt.References.PoonenStoll.EllipticBrauerData
import Fpt.References.PoonenStoll.HomogeneousSpace
import Fpt.References.PoonenStoll.FunctionRestriction
import Fpt.References.PoonenStoll.OriginPolarization

/-! Computing a value of the homogeneous-space pairing directly on cochains.
The only divisor lift needed for the diagonal is itself a cocycle. Its differential
is zero, with global rational-function lift one and all local Brauer lifts zero.
This calculation precedes the comparison with global arithmetic duality. -/

namespace Fpt.PoonenStoll.HomogeneousSpace
noncomputable section
open Fpt.CharThree Fpt.Kummer Fpt.EllipticGalois Fpt.CompletedPlace
open scoped DirectSum nonZeroDivisors
attribute [local instance] Classical.decEq
set_option genSizeOfSpec false
set_option genInjectivity false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {k : Type} [Field k] (a b : RatFunc k)
local notation "F" => RatFunc k
local notation "Fs" => SeparableClosure F
local notation "G" => Gal(Fs/F)
local notation "E" => shortModel a b
local notation "Z" => cocycles G (Points E Fs)

/-- In the trivialization given by z, these are the global function coefficients
and their restrictions to the completed torsors. -/
structure FunctionRows where
  functions : Brauer.FunctionFieldAction F (geometricCurve E).FunctionField
  localFunctions (v : Place k) : Brauer.FunctionFieldAction (FieldAt v)
    (geometricCurve ((shortModel a b).map (inclusion v))).FunctionField
  transport (v : Place k) : Brauer.FunctionTransportAlong (inclusion v) functions (localFunctions v)

variable {a b}

/-- Successive representatives and the equations they must satisfy. The
specialization below gives each of the four conditions on actual cochains. -/
structure LiftData (S D U : Type*) (rep : S → Prop) (proj : S → D → Prop)
    (div : D → U → Prop) (loc : U → Prop) where
  second : S
  represents : rep second
  divisors : D
  projects : proj second divisors
  functions : U
  divisor_eq : div divisors functions
  localizes : loc functions

/-- The two lifts in the homogeneous-space formula. The divisor of the
function 2-cocycle is tested as an equality of fractional ideals. The local
classes are actual classes of nonzero constants over the completions. -/
abbrev CochainLift (rows : FunctionRows a b) (z : Z) (y : shaGroup a b)
    (c : ⨁ v : Place k, Brauer.Group (FieldAt v)) :=
  LiftData Z C(G, Divisor.degreeZero z) (Connecting.twoCocycles G rows.functions.Functions)
    (fun second => QuotientAddGroup.mk' _ second = -y.val)
    (fun second divisors => ∀ σ : G, Divisor.abelMap z (divisors σ) = second.val σ)
    (fun divisors functions => ∀ σ τ : G,
    toPrincipalIdeal (geometricCurve E).CoordinateRing (geometricCurve E).FunctionField
      (Additive.toMul (functions.val (σ,τ))) =
      (PrincipalDivisors.divisorIdeal (geometricCurve E)
        ((Connecting.differential divisors).val (σ,τ)).val).toMul)
    (fun functions => ∀ v : Place k, (rows.localFunctions v).constantHTwo (c v) =
      Brauer.FunctionTransportAlong.onHTwo (rows.transport v) (QuotientAddGroup.mk' _ functions))

/-- Zero local invariants are exhibited on the diagonal using the signed lift
of the origin polarization. No invariants, reciprocity, or kernel theorem are
needed for the construction of these particular lifts. -/
def diagonalLift (rows : FunctionRows a b) (z : Z) (x : shaGroup a b)
    (hx : QuotientAddGroup.mk' _ z = x.val) : CochainLift rows z x 0 where
  second := -z
  represents := (map_neg _ _).trans (congrArg Neg.neg hx)
  divisors := Connecting.asCochain (-Divisor.lift z)
  projects σ := by
    change Divisor.abelMap z (-((Divisor.lift z).val σ)) = -(z.val σ)
    rw [map_neg, Divisor.abelMap_lift]
  functions := 0
  divisor_eq σ τ := by
    rw [Connecting.differential_asCochain]
    exact (toPrincipalIdeal _ _).map_one.trans (congrArg Additive.toMul
      (PrincipalDivisors.divisorIdeal (geometricCurve E)).map_zero.symm)
  localizes v := by simp

/-- Every pairing evaluated by the homogeneous-space formula is alternating on
the whole Tate–Shafarevich group. This step uses neither finiteness nor the
description of the radical. -/
theorem alternating_of_cochain_formula
    (B : ↥(shaGroup a b) →+ ↥(shaGroup a b) →+ QModZ)
    (r : ReciprocityData k) (rows : shaGroup a b → FunctionRows a b)
    (compute : ∀ (x y : shaGroup a b) (c : ⨁ v : Place k, Brauer.Group (FieldAt v)),
      CochainLift (rows x) (representative a b x) y c →
        B x y = r.total c) :
    ∀ x, B x x = 0 := by
  intro x
  exact (compute x x 0 (diagonalLift (rows x) _ x (representative_spec a b x))).trans (map_zero _)

end
end Fpt.PoonenStoll.HomogeneousSpace
