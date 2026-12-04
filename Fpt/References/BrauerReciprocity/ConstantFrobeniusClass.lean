import Fpt.References.MilneTate.LocalHilbertCyclic
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantExtensionTower

/-! The cyclic presentation at a constant stage uses arithmetic Frobenius.
Fixing this generator makes the normalization independent of the place. -/
namespace Fpt.BrauerReciprocity
open Fpt.MilneTate.BrauerStage FunctionField
noncomputable section
variable (k K : Type) [Field k] [Finite k] [Field K]
  [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]

theorem frobenius_generates (n : ℕ) [NeZero n]
    (s : Gal(fullConstantDegreeStage k K (SeparableClosure K) n/K)) :
    s ∈ Subgroup.zpowers (fullConstantDegreeFrobenius k K (SeparableClosure K) n) := by
  have hg : Subgroup.zpowers (fullConstantDegreeFrobenius k K (SeparableClosure K) n) = ⊤ := by
    apply (Subgroup.card_eq_iff_eq_top _).mp
    rw [Nat.card_zpowers,orderOf_fullConstantDegreeFrobenius,IsGalois.card_aut_eq_finrank,
      finrank_fullConstantDegreeStage]
  rw [hg]
  exact Subgroup.mem_top s

def constantFrobeniusClass (n : ℕ) [NeZero n] : Additive Kˣ →+
    finiteHTwo (fullConstantDegreeStage k K (SeparableClosure K) n) := by
  let C := fullConstantDegreeStage k K (SeparableClosure K) n
  letI : IsCyclic Gal(C/K) := isCyclic_fullConstantDegreeStage k K (SeparableClosure K) n
  exact cyclicClassAdd C (fullConstantDegreeFrobenius k K (SeparableClosure K) n) (frobenius_generates k K n)

theorem constantFrobeniusClass_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (constantFrobeniusClass k K n) := by
  let C := fullConstantDegreeStage k K (SeparableClosure K) n
  let g := fullConstantDegreeFrobenius k K (SeparableClosure K) n
  letI : IsCyclic Gal(C/K) := isCyclic_fullConstantDegreeStage k K (SeparableClosure K) n
  intro x
  obtain ⟨y,hy⟩ := (cyclicNormEquiv C g (frobenius_generates k K n)).surjective (Multiplicative.ofAdd x)
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨Additive.ofMul a,congrArg Multiplicative.toAdd hy⟩

end
end Fpt.BrauerReciprocity
