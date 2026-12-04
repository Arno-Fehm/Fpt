import Fpt.References.PoonenStoll.TorsorFunctions
import Fpt.References.MilneTate.BrauerLocal.TauCochains
import TauCeti.RepresentationTheory.Homological.ContCohomology.ConnectingMapComparison
import Mathlib.FieldTheory.Galois.Profinite

/-! The global lift from functions modulo constants to functions follows
from the vanishing of the third cohomology group of the scalar module. -/
namespace Fpt.PoonenStoll.Brauer.FunctionFieldAction
open Fpt.MilneTate.BrauerLocal TauCeti.ContCohomology
open _root_.ContinuousCohomology _root_.TauCeti.ContinuousCohomology
noncomputable section
set_option maxHeartbeats 1500000
variable {K L : Type} [Field K] [Field L] [Algebra (SeparableClosure K) L]
local notation "G" => Gal(SeparableClosure K/K)
variable (ρ : FunctionFieldAction K L)

def scalarSequence : DiscreteShortExact G (Scalars K) ρ.Functions ρ.Classes where
  incl := ρ.constants
  proj := ρ.modConstants
  incl_equivariant := ρ.constants_equivariant
  proj_equivariant := ρ.modConstants_equivariant
  incl_injective := ρ.constants_injective
  proj_surjective := ρ.modConstants_surjective
  exact := fun x => by
    change x ∈ ρ.modConstants.ker ↔ x ∈ ρ.constants.range
    rw [ρ.constants_exact]

theorem principalHTwo_surjective_of_scalarHThree
    [Subsingleton (continuousCohomology 3 (TauCeti.ofDiscreteModule ℤ G (Scalars K)))] :
    Function.Surjective ρ.principalHTwo := by
  intro y
  obtain ⟨f,h⟩ := ρ.scalarSequence.explicitCoeff2_proj_surjective_of_subsingleton (tauHTwo G ρ.Classes y)
  let x := (tauHTwo G ρ.Functions).symm f
  refine ⟨x,(tauHTwo G ρ.Classes).injective ?_⟩
  apply (tauHTwo_map G ρ.Functions (ContinuousMonoidHom.id G) ρ.modConstants
    continuous_of_discreteTopology ρ.modConstants_equivariant x).trans
  exact (congrArg (explicitCoeff2 G ρ.Functions ρ.scalarSequence.projDistribMulActionHom
    continuous_of_discreteTopology) ((tauHTwo G ρ.Functions).apply_symm_apply f)).trans h

end
end Fpt.PoonenStoll.Brauer.FunctionFieldAction
