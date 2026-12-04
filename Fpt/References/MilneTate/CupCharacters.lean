import Fpt.References.MilneTate.CupRestriction
import Fpt.References.MilneTate.LocalHilbertCup

/-! The sign-valued cup of two quadratic characters commutes with
restriction of the profinite Galois group. -/

namespace Fpt.MilneTate
open Fpt.Kummer Fpt.MilneLocalEuler.Shapiro Fpt.PoonenStoll.Connecting
noncomputable section

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

def characterCup (χ ψ : Character G) : hTwo G MuTwo :=
  cup11 muProduct muProduct_equivariant (QuotientAddGroup.mk' _ (signCocycle χ.toMul))
    (QuotientAddGroup.mk' _ (signCocycle ψ.toMul))

@[simp] theorem characterCup_zero_left (ψ : Character G) : characterCup 0 ψ = 0 := by
  have zero : signCocycle (0 : Character G).toMul = 0 := rfl
  unfold characterCup
  rw [zero,map_zero,map_zero]
  rfl

theorem characterCup_restrict (r : H →ₜ* G) (χ ψ : Character G) :
    restrictMuTwo r (characterCup χ ψ) =
      characterCup (Additive.ofMul (χ.toMul.comp r)) (Additive.ofMul (ψ.toMul.comp r)) := by
  unfold restrictMuTwo characterCup
  rw [cup11_mk,cup11_mk,mapHTwo_mk]
  apply congrArg; apply Subtype.ext; apply ContinuousMap.ext; rintro ⟨g,h⟩
  rfl

theorem signToBrauer_characterCup (K : Type*) [Field K]
    (χ ψ : Character Gal(SeparableClosure K/K)) :
    signToBrauer K (characterCup χ ψ) = quadraticCharacterCup K ψ.toMul χ.toMul := rfl

end
end Fpt.MilneTate
