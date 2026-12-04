import Fpt.References.MilneTate.ScalarTrace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A trace on local sign cohomology that detects the Hilbert symbol.
This construction makes a choice of a linear functional for each
field. Compatibility between fields is a separate condition. -/
namespace Fpt.MilneTate
open Fpt.PoonenStoll Fpt.PoonenStoll.Connecting Fpt.MilneLocalEuler
open Fpt.MilneLocalEuler.Shapiro ClassFieldTheory
noncomputable section
variable {K : Type*} [Field K] [NeZero (2:K)] [NeZero (2:SeparableClosure K)]
local notation "G" => Gal(SeparableClosure K/K)

theorem exists_local_trace (B : HilbertPairing K 2) (hB : B.IsLocalHilbertPairing)
    [Nontrivial (squareClasses K)] :
    ∃ tr : hTwo G MuTwo →+ ZMod 2, ∃ ξ η : Character G, tr (characterCup ξ η) ≠ 0 := by
  obtain ⟨a,ha⟩ := exists_ne (1 : squareClasses K)
  have nz : ¬ ∀ b, squareClassCup K a b = 0 :=
    fun h => ha ((squareClassCup_nondegenerate_of_hilbert B hB).1 a h)
  obtain ⟨b,hb⟩ := Classical.not_forall.mp nz
  let e := squareClassCharacterEquiv (K:=K) (S:=SeparableClosure K)
  let ξ : Character G := Additive.ofMul (e b)
  let η : Character G := Additive.ofMul (e a)
  have hn : characterCup ξ η ≠ 0 := fun h =>
    hb ((congrArg (signToBrauer K) h).trans (map_zero _))
  letI : Module (ZMod 2) (hTwo G MuTwo) := AddCommGroup.zmodModule two_smul_sign_class
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2) hn
  exact ⟨f.toAddMonoidHom,ξ,η,hf⟩

end
end Fpt.MilneTate
