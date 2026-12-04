import Fpt.References.MilneTate.LocalHilbertStageCohomology
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.GeometricConstantExtension

/-! Tsen's theorem in the continuous Brauer group used by the manuscript.
Every continuous class inflates from a finite Galois stage, where
Yamaguchi proves the vanishing for the actual geometric constant field. -/
namespace Fpt.BrauerReciprocity
open Fpt.PoonenStoll Fpt.MilneTate.BrauerStage FunctionField
noncomputable section

theorem continuousBrauer_trivial_of_finite_stages (K : Type) [Field K]
    (zero : ∀ (E : Stage K) (z : finiteHTwo E), z = 0) (c : Brauer.Group K) : c = 0 := by
  obtain ⟨E,z,rfl⟩ := exists_inflated_class c
  rw [zero E z,map_zero]

theorem geometric_brauer_eq_zero (k K Ω : Type) [Field k] [Finite k] [Field K] [Field Ω]
    [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
    [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω] [IsSepClosed Ω]
    (c : Brauer.Group (geometricConstantExtension k K Ω)) : c = 0 :=
  continuousBrauer_trivial_of_finite_stages _ (fun E z =>
    geometricConstantExtension_galoisUnitsH2_eq_zero k K Ω E z) c

end
end Fpt.BrauerReciprocity
