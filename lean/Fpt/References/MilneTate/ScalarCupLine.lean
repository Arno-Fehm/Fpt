import Fpt.References.MilneTate.HilbertCupFactor
import Fpt.References.MilneTate.LocalHilbertComparison
import Fpt.References.MilneTate.LocalHilbertBilinear
import Fpt.References.MilneTate.WeilTwoSigns

/-! The two possible scalar cup classes in a local field. For any field
admitting the quadratic Hilbert pairing, every nonzero quadratic cup is
the same element of its actual cohomological Brauer group. -/
namespace Fpt.MilneTate
open Fpt.MilneLocalEuler Fpt.PoonenStoll ClassFieldTheory
noncomputable section
variable {K : Type*} [Field K] [NeZero (2:K)] [NeZero (2:SeparableClosure K)]

def hilbertBits (B : HilbertPairing K 2) :
    Additive (squareClasses K) →+ Additive (squareClasses K) →+ ZMod 2 where
  toFun a := (muTwoRootsEquiv K).symm.toAddMonoidHom.comp (B a.toMul).toAdditive
  map_zero' := by
    apply AddMonoidHom.ext; intro z
    change (muTwoRootsEquiv K).symm (Additive.ofMul (B 1 z.toMul)) = 0
    rw [map_one]
    exact map_zero _
  map_add' a b := by
    apply AddMonoidHom.ext; intro z
    change (muTwoRootsEquiv K).symm (Additive.ofMul (B (a.toMul*b.toMul) z.toMul)) = _
    have e := DFunLike.congr_fun (map_mul B (a.toMul : PowerClassGroup K 2)
      (b.toMul : PowerClassGroup K 2)) (z.toMul : PowerClassGroup K 2)
    exact (congrArg (fun w : rootsOfUnity 2 K => (muTwoRootsEquiv K).symm (Additive.ofMul w)) e).trans
      (map_add (muTwoRootsEquiv K).symm _ _)

theorem hilbertBits_eq_zero_iff (B : HilbertPairing K 2) (a b : Additive (squareClasses K)) :
    hilbertBits B a b = 0 ↔ B a.toMul b.toMul = 1 :=
  (muTwoRootsEquiv K).symm.map_eq_zero_iff

theorem exists_injective_hilbert_cup_factor (B : HilbertPairing K 2) (hB : B.IsLocalHilbertPairing)
    [Nontrivial (squareClasses K)] :
    ∃ f : ZMod 2 →+ Brauer.Group K, Function.Injective f ∧
      ∀ a b : Additive (squareClasses K), squareClassCup K a.toMul b.toMul = f (hilbertBits B a b) := by
  classical
  have zero (a b : Additive (squareClasses K)) :
      hilbertBits B a b = 0 ↔ squareClassCupPairing K a b = 0 :=
    (hilbertBits_eq_zero_iff B a b).trans (hilbert_symbol_one_iff_cup_zero B hB _ _)
  have nonzero : ∃ a b, hilbertBits B a b = 1 := by
    obtain ⟨a,ha⟩ := exists_ne (1 : squareClasses K)
    have hex : ¬ ∀ b, B a b = 1 := fun hz => ha (hB.2.2.1.1 a hz)
    obtain ⟨b,hb⟩ := Classical.not_forall.mp hex
    let s := hilbertBits B (Additive.ofMul a) (Additive.ofMul b)
    have hs : s ≠ 0 := fun h => hb ((hilbertBits_eq_zero_iff B _ _).mp h)
    exact ⟨Additive.ofMul a,Additive.ofMul b,(by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) s hs⟩
  obtain ⟨f,hf,_⟩ := existsUnique_hilbert_factor (hilbertBits B) (squareClassCupPairing K)
    (fun a b => (zero a b).mp) nonzero
  exact ⟨f,hilbert_factor_injective _ _ f hf (fun a b => (zero a b).mpr) nonzero,hf⟩

end
end Fpt.MilneTate
