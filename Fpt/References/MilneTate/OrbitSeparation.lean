import Fpt.References.MilneTate.CupNorm
import Fpt.References.MilneTate.LocalNormTransferCharacters
import Fpt.References.MilneTate.LocalNormTransferClosures
import Fpt.References.MilneTate.LocalNormTransferWitness
import Fpt.References.MilneTate.ScalarTrace

/-! Corestriction detects quadratic cups on torsion orbits of size
at most three once the base trace detects one local Hilbert symbol. -/
namespace Fpt.MilneTate
open Fpt.MilneLocalEuler Fpt.MilneLocalEuler.Shapiro Fpt.PoonenStoll.Connecting
open ClassFieldTheory MulAction
noncomputable section
variable {K X : Type*} [Field K] [CharP K 3] [NeZero (2 : SeparableClosure K)]
  [MulAction Gal(SeparableClosure K/K) X] [TopologicalSpace X] [DiscreteTopology X]
  [ContinuousSMul Gal(SeparableClosure K/K) X] [IsPretransitive Gal(SeparableClosure K/K) X]
  [Fintype X] (r : X)
local notation "G" => Gal(SeparableClosure K/K)
local notation "H" => stabilizer G r
local notation "L" => IntermediateField.fixedField H
variable {D : Type*} [AddCommGroup D]

private local instance baseTwo {F : Type*} [Field F] [NeZero (2 : SeparableClosure F)] :
    NeZero (2 : F) := ⟨fun h => (NeZero.ne (2 : SeparableClosure F)) (by
  simpa only [map_ofNat,map_zero] using congrArg (algebraMap F (SeparableClosure F)) h)⟩

theorem exists_traced_orbit_cup (size : Nat.card X ≤ 3) (card : Nat.card (squareClasses K) = 4)
    [Nontrivial (squareClasses K)] (B : HilbertPairing K 2) (hB : B.IsLocalHilbertPairing)
    (tr : hTwo G MuTwo →+ D) (hw : ∃ ξ η : Character G, tr (characterCup ξ η) ≠ 0) :
    ∃ ξ η : Character H, tr (stabilizerCorestriction r (characterCup ξ η)) ≠ 0 := by
  letI := finite_fixedField H (stabilizer_isOpen G r)
  have degree : Module.finrank K L ≤ 3 := (orbit_field_degree r).le.trans size
  obtain ⟨a,b,hn⟩ := exists_nonzero_pairing_norm K L degree card
    (fun u v => squareClassCup K v u) (squareClassCup_nondegenerate_of_hilbert B hB).1
  let χ : Character G := Additive.ofMul (quadraticCharacterMap (S:=SeparableClosure K) a)
  refine ⟨restrictCharacter r χ, stabilizerUnitCharacter r b, ?_⟩
  rw [corestriction_character_projection, transferCharacter_norm]
  apply characterCup_detected_after_trace B hB tr hw
  intro he
  apply hn
  exact (congrArg (signToBrauer K) he).trans (map_zero _)

theorem orbit_character_separates (size : Nat.card X ≤ 3) (card : Nat.card (squareClasses K) = 4)
    [Nontrivial (squareClasses K)] [Nontrivial (squareClasses L)] [NeZero (2 : SeparableClosure L)]
    (B : HilbertPairing K 2) (hB : B.IsLocalHilbertPairing)
    (C : HilbertPairing L 2) (hC : C.IsLocalHilbertPairing)
    (tr : hTwo G MuTwo →+ D) (hw : ∃ ξ η : Character G, tr (characterCup ξ η) ≠ 0)
    (χ : Character H) (hχ : ∀ ψ, tr (stabilizerCorestriction r (characterCup χ ψ)) = 0) : χ = 0 := by
  apply characterCup_separation_of_equiv (stabilizerAbsoluteGaloisEquiv H (stabilizer_isOpen G r))
    (characterCup_separates_after_trace C hC) (tr.comp (stabilizerCorestriction r))
    (exists_traced_orbit_cup r size card B hB tr hw) χ hχ

end
end Fpt.MilneTate
