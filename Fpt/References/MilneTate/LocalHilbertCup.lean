import Fpt.References.MilneTate.CupTwo
import Fpt.References.MilneLocalEuler.SquareClasses

/-! The quadratic norm-residue cup in the continuous cochain model.
The first entry specifies the radical extension and the second entry
specifies the prospective norm. -/
namespace Fpt.MilneTate
open Fpt.Kummer Fpt.MilneLocalEuler Fpt.PoonenStoll Fpt.PoonenStoll.Connecting
noncomputable section

/-- In additive sign coordinates, the coefficient pairing is multiplication modulo two. -/
def muProduct : MuTwo →+ MuTwo →+ MuTwo := AddMonoidHom.mul (R:=ZMod 2)

theorem muProduct_equivariant {G : Type*} [Group G] (g : G) (a b : MuTwo) :
    muProduct (g • a) (g • b) = g • muProduct a b := rfl

def signCocycle {G : Type*} [Group G] [TopologicalSpace G] (χ : G →ₜ* SignGroup) :
    cocycles G MuTwo := ⟨fun g => (χ g).toAdd,
      (continuous_of_discreteTopology (f := fun z : SignGroup => (z.toAdd : MuTwo))).comp χ.continuous,
      fun g h => congrArg Multiplicative.toAdd (map_mul χ g h)⟩

variable (K : Type*) [Field K]
local notation "Ks" => SeparableClosure K
local notation "Gk" => Gal(Ks/K)

def brauerSign : MuTwo →+ Brauer.Scalars K := muTwoSign Ks

/-- The quadratic cup pairing on continuous characters, with values in
the actual cohomological Brauer group of the field. -/
def quadraticCharacterCup (χ ψ : Gk →ₜ* SignGroup) : Brauer.Group K :=
  signToBrauer K (cup11 muProduct muProduct_equivariant
    (QuotientAddGroup.mk' _ (signCocycle ψ)) (QuotientAddGroup.mk' _ (signCocycle χ)))

/-- The quadratic Brauer class attached to two square classes. -/
def squareClassCup [NeZero (2:Ks)] (a b : squareClasses K) : Brauer.Group K :=
  quadraticCharacterCup K (squareClassCharacterEquiv (S:=Ks) a) (squareClassCharacterEquiv (S:=Ks) b)

theorem squareClassCup_mk [NeZero (2:Ks)] (a b : Kˣ) :
    squareClassCup K (QuotientGroup.mk a) (QuotientGroup.mk b) =
      quadraticCharacterCup K (quadraticCharacterMap (S:=Ks) a) (quadraticCharacterMap (S:=Ks) b) := rfl

theorem sign_cases (s : SignGroup) : s = 1 ∨ s = Multiplicative.ofAdd 1 :=
  (by decide : ∀ s : SignGroup, s = 1 ∨ s = Multiplicative.ofAdd 1) s

private def unitCochain (χ : Gk →ₜ* SignGroup) (r : Brauer.Scalars K) : C(Gk,Brauer.Scalars K) :=
  ⟨fun g => if χ g = 1 then 0 else r,
    (continuous_of_discreteTopology (f := fun s : SignGroup => if s = 1 then (0 : Brauer.Scalars K) else r)).comp χ.continuous⟩

/-- A twisted sign eigenvector gives an explicit nullhomotopy of the quadratic cup. -/
theorem quadraticCharacterCup_zero_of_twisted_eigenvector (χ ψ : Gk →ₜ* SignGroup)
    (r : Brauer.Scalars K)
    (hr : ∀ g : Gk, g • r = brauerSign K (ψ g).toAdd +
      (if χ g = 1 then r else -r)) :
    quadraticCharacterCup K χ ψ = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨unitCochain K χ r,?_⟩
  apply Subtype.ext
  apply ContinuousMap.ext
  rintro ⟨g,h⟩
  change (if χ g = 1 then 0 else r) + g • (if χ h = 1 then 0 else r) -
    (if χ (g*h) = 1 then 0 else r) = brauerSign K ((ψ g).toAdd * (χ h).toAdd)
  rcases sign_cases (χ g) with h₁ | h₁ <;> rcases sign_cases (χ h) with h₂ | h₂ <;>
    simp only [map_mul,h₁,h₂,one_mul,mul_one,if_true,smul_zero,add_zero,zero_add,sub_zero,
      show (1 : SignGroup).toAdd = (0 : ZMod 2) from rfl, mul_zero, mul_one, map_zero,
      show (Multiplicative.ofAdd (1 : ZMod 2)).toAdd = 1 from rfl,
      show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide,
      show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 by decide,if_false] <;>
    try (rw [hr g]; simp only [h₁,ite_true,show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide,ite_false])
  all_goals try abel
  all_goals exact (map_zero (brauerSign K)).symm

end
end Fpt.MilneTate
