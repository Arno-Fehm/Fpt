import Fpt.References.MilneTate.CupTwo
import Fpt.References.MilneLocalEuler.EllipticFixed

/-! The two-Weil cup on actual elliptic curves and its scalar, Brauer-valued
form. The zero value on singular Weierstrass models permits a uniform family
indexed by all of the models used in the public Tate-system type. -/

namespace Fpt.MilneTate
open Fpt.Kummer Fpt.EllipticGalois Fpt.PoonenStoll Fpt.PoonenStoll.Connecting
open Fpt.MilneLocalEuler
noncomputable section
attribute [local instance] Classical.decEq

variable {K : Type} [Field K] [CharP K 3]
local notation "S" => SeparableClosure K
local notation "G" => Gal(SeparableClosure K/K)

/-- In odd characteristic the geometric two-torsion is a Klein four-group. -/
theorem geometricKlein (E : WeierstrassCurve K) [E.IsElliptic] : IsAddKleinFour (GeometricTwo E) := by
  let : NeZero (2 : S) := ⟨fun h => by have := (CharP.cast_eq_zero_iff S 3 2).mp h; omega⟩
  apply kleinFour_of_card
  let V := GeometricTwo E
  have three := three_geometric_nonzero E
  let : Finite (NonzeroPoints V) := Nat.finite_of_card_ne_zero (three ▸ (by decide : (3:ℕ) ≠ 0))
  rw [← Nat.card_congr (Equiv.optionSubtypeNe (0 : V)), Finite.card_option]
  exact congrArg (· + 1) three

/-- The cup of elliptic degree-one classes, retaining its degree-two
cohomology class before application of a local invariant. -/
def ellipticCup (E : WeierstrassCurve K) :
    HOneTwo (geometricCoboundary E) →+ HOneTwo (geometricCoboundary E) →+ hTwo G MuTwo := by
  classical
  by_cases h : E.IsElliptic
  · let : IsAddKleinFour (GeometricTwo E) := geometricKlein E
    exact twoCup G (Points E S)
  · exact 0

theorem ellipticCup_transport (E E' : WeierstrassCurve K) [E.IsElliptic] [E'.IsElliptic]
    (e : Points E S ≃+ Points E' S) (he : EquivariantOnTwo (Γ := G) e)
    (x y : HOneTwo (geometricCoboundary E)) :
    ellipticCup E' (transportHOneTwo e he x) (transportHOneTwo e he y) = ellipticCup E x y := by
  classical
  let : IsAddKleinFour (GeometricTwo E) := geometricKlein E
  let : IsAddKleinFour (GeometricTwo E') := geometricKlein E'
  simpa only [ellipticCup, dif_pos (inferInstance : E.IsElliptic),
    dif_pos (inferInstance : E'.IsElliptic)] using twoCup_transport e he x y

/-- Embedding the signs into the separable closure's units gives the
Brauer class to which the local invariant is applied. -/
def ellipticBrauerCup (E : WeierstrassCurve K) :
    HOneTwo (geometricCoboundary E) →+ HOneTwo (geometricCoboundary E) →+ Brauer.Group K where
  toFun x := (signToBrauer K).comp (ellipticCup E x)
  map_zero' := by ext y; simp
  map_add' x x' := AddMonoidHom.ext fun y => by simp

end
end Fpt.MilneTate
