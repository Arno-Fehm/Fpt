import Fpt.References.MilneTate.LocalHilbertNorm
import Fpt.References.MilneTate.LocalHilbertQuadraticAlgebra
import Nyll.ClassFieldTheory.Definitions.HilbertSymbols.IsLocalHilbertPairing

/-! Comparison of the Hilbert norm criterion with the binary quadratic norm. -/
namespace Fpt.MilneTate
open Fpt.MilneLocalEuler ClassFieldTheory
noncomputable section

theorem hilbert_symbol_one_iff_binary_norm {K : Type*} [Field K] (B : HilbertPairing K 2)
    (hB : B.IsLocalHilbertPairing) (a b : Kˣ) :
    B.symbol a b = 1 ↔ ∃ x y : K, (b:K) = x^2-(a:K)*y^2 :=
  (hB.2.2.2 a b).trans (quadratic_norm_iff a b)

theorem squareClassCup_zero_of_hilbert_trivial {K : Type*} [Field K] [NeZero (2:SeparableClosure K)]
    (B : HilbertPairing K 2) (hB : B.IsLocalHilbertPairing) (a b : Kˣ) (hu : B.symbol a b = 1) :
    squareClassCup K (QuotientGroup.mk a) (QuotientGroup.mk b) = 0 := by
  obtain ⟨x,y,h⟩ := (hilbert_symbol_one_iff_binary_norm B hB a b).mp hu
  exact squareClassCup_zero_of_norm a b x y h

end
end Fpt.MilneTate
