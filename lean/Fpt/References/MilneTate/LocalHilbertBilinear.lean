import Fpt.References.MilneTate.LocalHilbertCup

/-! Bimultiplicativity of the absolute quadratic cup on square classes. -/
namespace Fpt.MilneTate
open Fpt.Kummer Fpt.MilneLocalEuler Fpt.PoonenStoll Fpt.PoonenStoll.Connecting
noncomputable section

def signToCocycles (G : Type*) [Group G] [TopologicalSpace G] :
    Additive (G →ₜ* SignGroup) →+ cocycles G MuTwo where
  toFun χ := signCocycle χ.toMul
  map_zero' := by apply Subtype.ext; funext g; rfl
  map_add' χ ψ := by apply Subtype.ext; funext g; rfl

variable (K : Type*) [Field K] [NeZero (2:SeparableClosure K)]

def squareClassToHOne : Additive (squareClasses K) →+
    continuousHOne Gal(SeparableClosure K/K) MuTwo :=
  (QuotientAddGroup.mk' _).comp ((signToCocycles _).comp
    (squareClassCharacterEquiv (K:=K) (S:=SeparableClosure K)).toAdditive.toAddMonoidHom)

private def pullPairing {A B C D : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] (e : A →+ B) (p : B →+ B →+ C) (f : C →+ D) :
    A →+ A →+ D where
  toFun a := f.comp ((p.flip (e a)).comp e)
  map_zero' := AddMonoidHom.ext fun b => by
    change f (p (e b) (e 0)) = 0
    rw [map_zero e,map_zero (p (e b)),map_zero f]
  map_add' a c := AddMonoidHom.ext fun b => by
    change f (p (e b) (e (a+c))) = f (p (e b) (e a)) + f (p (e b) (e c))
    rw [map_add e,map_add (p (e b)),map_add f]

/-- Evaluates definitionally to the quadratic cup, with both group laws
bundled in the additive language used for the Brauer group. -/
def squareClassCupPairing : Additive (squareClasses K) →+ Additive (squareClasses K) →+ Brauer.Group K :=
  pullPairing (squareClassToHOne K) (cup11 muProduct muProduct_equivariant) (signToBrauer K)

@[simp] theorem squareClassCupPairing_apply (a b : Additive (squareClasses K)) :
    squareClassCupPairing K a b = squareClassCup K a.toMul b.toMul := rfl

end
end Fpt.MilneTate
