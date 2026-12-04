import Fpt.References.MilneTate.BrauerLocal.Carry
import Fpt.References.MilneTate.BrauerLocal.TauInvariant

/-! The invariant of the explicit cyclic carry used by Fpt at an
arithmetic Frobenius generator. -/
namespace Fpt.MilneTate.BrauerLocal
open Fpt.MilneTate.BrauerStage TauCeti TauCeti.ClassFieldTheory
noncomputable section
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (E : Stage K) [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [ValuativeExtension K E] [IsUnramified K E]
  [IsCyclic Gal(E/K)]
local notation "Fr" => frobeniusAlgEquiv (K := K) (L := E)

/-- The carry cocycle of a ground-field coefficient has invariant equal to
its integral valuation divided by the unramified layer degree. -/
theorem invariant_frobeniusCarry (hg : ∀ s : Gal(E/K), s ∈ Subgroup.zpowers Fr) (a : Kˣ) :
    invariant K (inflation E (cyclicClassAdd E Fr hg (Additive.ofMul a))) =
      (((normalizedValuation K a).toAdd / Module.finrank K E : ℚ) : AddCircle (1 : ℚ)) := by
  rw [invariant_unramified]
  have eq : cyclicClassAdd E Fr hg (Additive.ofMul a) = unramifiedClass K E (Additive.ofMul a) :=
    (cyclicClassAdd_eq_tau E Fr hg a).trans
      (congrArg (fun f => f (Additive.ofMul a)) (unramifiedClass_eq_cyclicClass K E hg)).symm
  rw [eq, unramifiedInv_unramifiedClass]

end
end Fpt.MilneTate.BrauerLocal
