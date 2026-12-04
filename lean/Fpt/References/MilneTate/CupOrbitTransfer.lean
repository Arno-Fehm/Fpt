import Fpt.References.MilneTate.CupPermutationOrbits
import Fpt.References.MilneTate.CupTransferPairing

/-! The finite-orbit formula for the two-torsion permutation cup,
including the reduction of its radical to trace pairings on the
individual stabilizers. -/

namespace Fpt.MilneTate
open Fpt.Kummer Fpt.MilneLocalEuler.Shapiro Fpt.PoonenStoll.Connecting MulAction
noncomputable section

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X]
  [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] [Fintype X]
local notation "Ω" => orbitRel.Quotient G X
variable [Fintype (orbitRel.Quotient G X)] [∀ i : orbitRel.Quotient G X, Fintype i.orbit]

def orbitRepresentative (i : Ω) : i.orbit := ⟨i.out,orbitRel.Quotient.mem_orbit.mpr i.out_eq'⟩

theorem permutationCup_eq_sum_corestriction (x y : continuousHOne G (Functions X)) :
    cup11 (permutationDot X) permutationDot_equivariant x y = ∑ i : Ω,
      stabilizerCorestriction (orbitRepresentative i) (characterCup
        (transitiveEquiv (orbitRepresentative i) (splitHOne G X x i))
        (transitiveEquiv (orbitRepresentative i) (splitHOne G X y i))) := by
  rw [permutationCup_orbits]
  exact Finset.sum_congr rfl fun i _ => permutationCup_eq_corestriction _ _ _

theorem permutationCup_radical_zero_of_stabilizers {C : Type*} [AddCommGroup C] (inv : hTwo G MuTwo →+ C)
    (sep : ∀ (i : Ω) (χ : Character (stabilizer G (orbitRepresentative i))),
      (∀ ψ, inv (stabilizerCorestriction (orbitRepresentative i) (characterCup χ ψ)) = 0) → χ = 0)
    (x : continuousHOne G (Functions X))
    (hx : ∀ y, inv (cup11 (permutationDot X) permutationDot_equivariant x y) = 0) : x = 0 := by
  apply permutationCup_radical_zero_of_orbits inv _ x hx
  intro i u h
  let e := transitiveEquiv (G:=G) (orbitRepresentative i)
  apply e.injective
  rw [map_zero]
  apply sep
  intro ψ
  obtain ⟨v,rfl⟩ := e.surjective ψ
  exact (congrArg inv (permutationCup_eq_corestriction (orbitRepresentative i) u v)).symm.trans (h v)

end
end Fpt.MilneTate
