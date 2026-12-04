import Fpt.References.MilneTate.ScalarCupLine
import Fpt.References.MilneTate.CupCharacters
import Fpt.References.MilneTate.BrauerKummer

/-! One nonzero transferred scalar cup suffices for nondegeneracy on
every quadratic character of an orbit field. -/
namespace Fpt.MilneTate
open Fpt.PoonenStoll Fpt.PoonenStoll.Connecting Fpt.MilneLocalEuler
open Fpt.MilneLocalEuler.Shapiro ClassFieldTheory
noncomputable section
variable {K : Type*} [Field K] [NeZero (2:K)] [NeZero (2:SeparableClosure K)]
local notation "G" => Gal(SeparableClosure K/K)

private def characterClass (χ : Character G) : squareClasses K :=
  (squareClassCharacterEquiv (S:=SeparableClosure K)).symm χ.toMul

private theorem brauerCharacterClass (χ ψ : Character G) :
    signToBrauer K (characterCup χ ψ) = squareClassCup K (characterClass ψ) (characterClass χ) := by
  rw [signToBrauer_characterCup]
  simp only [squareClassCup,characterClass,MulEquiv.apply_symm_apply]

variable (B : HilbertPairing K 2) (hB : B.IsLocalHilbertPairing) [large : Nontrivial (squareClasses K)]
include hB large

private theorem same_nonzero_cup (χ ψ ξ η : Character G)
    (h : characterCup χ ψ ≠ 0) (h' : characterCup ξ η ≠ 0) :
    characterCup χ ψ = characterCup ξ η := by
  obtain ⟨f,_,hf⟩ := exists_injective_hilbert_cup_factor B hB
  have factor (u v : Character G) : signToBrauer K (characterCup u v) =
      f (hilbertBits B (Additive.ofMul (characterClass v)) (Additive.ofMul (characterClass u))) :=
    (brauerCharacterClass u v).trans (hf (Additive.ofMul (characterClass v)) (Additive.ofMul (characterClass u)))
  have val (u v : Character G) (hn : characterCup u v ≠ 0) :
      signToBrauer K (characterCup u v) = f 1 := by
    rw [factor]
    congr 1
    apply (by decide : ∀ s : ZMod 2, s ≠ 0 → s = 1)
    intro he
    apply hn
    apply signToBrauer_injective K
    rw [map_zero,factor,he,map_zero]
  exact signToBrauer_injective K ((val χ ψ h).trans (val ξ η h').symm)

theorem characterCup_detected_after_trace {D : Type*} [AddCommGroup D] (tr : hTwo G MuTwo →+ D)
    (witness : ∃ ξ η : Character G, tr (characterCup ξ η) ≠ 0)
    (χ ψ : Character G) (h : characterCup χ ψ ≠ 0) : tr (characterCup χ ψ) ≠ 0 := by
  obtain ⟨ξ,η,nonzero⟩ := witness
  have hn : characterCup ξ η ≠ 0 := fun he => nonzero (by rw [he,map_zero])
  rwa [same_nonzero_cup B hB χ ψ ξ η h hn]

theorem characterCup_separates_after_trace {D : Type*} [AddCommGroup D] (tr : hTwo G MuTwo →+ D)
    (witness : ∃ ξ η : Character G, tr (characterCup ξ η) ≠ 0)
    (χ : Character G) (rad : ∀ ψ, tr (characterCup χ ψ) = 0) : χ = 0 := by
  obtain ⟨ξ,η,nonzero⟩ := witness
  have hn : characterCup ξ η ≠ 0 := fun h => nonzero (by rw [h,map_zero])
  have zero (ψ : Character G) : characterCup χ ψ = 0 := by
    by_contra h
    exact nonzero ((congrArg tr (same_nonzero_cup B hB χ ψ ξ η h hn)).symm.trans (rad ψ))
  have hc : characterClass χ = 1 := (squareClassCup_nondegenerate_of_hilbert B hB).2 _ (by
    intro a
    let ψ : Character G := Additive.ofMul (squareClassCharacterEquiv (S:=SeparableClosure K) a)
    have ha : characterClass ψ = a := (squareClassCharacterEquiv (S:=SeparableClosure K)).symm_apply_apply a
    rw [← ha,← brauerCharacterClass,zero,map_zero])
  change χ.toMul = 1
  exact (squareClassCharacterEquiv (S:=SeparableClosure K)).symm.injective (hc.trans (map_one _).symm)

end
end Fpt.MilneTate
