import Fpt.References.MilneTate.CupCharacters
import Fpt.References.MilneTate.LocalHilbertBilinear
import Fpt.References.MilneTate.LocalHilbertPerfect
import Fpt.References.MilneTate.Definitions
import Fpt.References.BrauerReciprocity.TameCompare

/-! Bimultiplicativity of the traced cup of the quadratic characters of
two global functions after restriction to a completion. -/

namespace Fpt.BrauerReciprocity
open Fpt.CompletedPlace Fpt.MilneTate Fpt.MilneLocalEuler Fpt.MilneLocalEuler.Shapiro
open Fpt.PoonenStoll.Connecting Fpt.Kummer
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
variable {k : Type} [Field k] [CharP k 3] [Finite k]
local notation "K(" p ")" => FieldAt p
local notation "G(" p ")" => Gal(SeparableClosure (K(p))/K(p))

private local instance placeChar (P : Place k) : CharP (FieldAt P) 3 :=
  charP_of_injective_ringHom (inclusion P).injective 3

def localUnitCharacter (p : Place k) : Additive (RatFunc k)ˣ →+ Character G(p) := by
  let := neZero_two_at_place p (K(p))
  exact (quadraticCharacterMap (S:=SeparableClosure (K(p)))).toAdditive.comp
    (Units.map (inclusion p).toMonoidHom).toAdditive

private def pullCup {A B C D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    (f : A →+ B) (cup : B →+ B →+ C) (tr : C →+ D) : A →+ A →+ D where
  toFun a := tr.comp ((cup.flip (f a)).comp f)
  map_zero' := AddMonoidHom.ext fun b => by
    change tr (cup (f b) (f 0))=0
    rw [map_zero,map_zero,map_zero]
  map_add' x y := AddMonoidHom.ext fun b => by
    change tr (cup (f b) (f (x+y))) = tr (cup (f b) (f x)) + tr (cup (f b) (f y))
    rw [map_add,map_add,map_add]

private def characterPairing (Γ : Type*) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] :
    Character Γ →+ Character Γ →+ hTwo Γ MuTwo := by
  let f : Character Γ →+ continuousHOne Γ MuTwo := (QuotientAddGroup.mk' _).comp (signToCocycles Γ)
  let c : continuousHOne Γ MuTwo →+ continuousHOne Γ MuTwo →+ hTwo Γ MuTwo :=
    cup11 (G:=Γ) muProduct muProduct_equivariant
  exact pullCup f c.flip (AddMonoidHom.id _)

def traceUnitCup (p : Place k) (tr : hTwo G(p) MuTwo →+ ZMod 2) :
    Additive (RatFunc k)ˣ →+ Additive (RatFunc k)ˣ →+ ZMod 2 :=
  pullCup (localUnitCharacter p) (characterPairing G(p)) tr

theorem traceUnitCup_apply (p : Place k) (tr : hTwo G(p) MuTwo →+ ZMod 2) (a b : (RatFunc k)ˣ) :
    traceUnitCup p tr (Additive.ofMul a) (Additive.ofMul b) =
      tr (characterCup (localUnitCharacter p (Additive.ofMul b)) (localUnitCharacter p (Additive.ofMul a))) := rfl

end
end Fpt.BrauerReciprocity
