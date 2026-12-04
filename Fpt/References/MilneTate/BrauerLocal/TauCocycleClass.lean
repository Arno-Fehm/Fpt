import Fpt.References.MilneTate.BrauerLocal.TauComparison
import Fpt.References.MilneTate.BrauerLocal.TauCochains

/-! The finite-layer equivalence sends an absolute cocycle to the class
of exactly the same function in TauCeti's explicit cochain complex. -/
namespace Fpt.MilneTate.BrauerLocal
open Fpt.PoonenStoll Fpt.PoonenStoll.Connecting Fpt.MilneTate.BrauerStage
open TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
noncomputable section

def tauScalarCocycle {K : Type} [Field K]
    (z : twoCocycles Gal(SeparableClosure K/K) (Brauer.Scalars K)) :
    Z2 (AbsoluteGaloisGroup K) (UnitsCoeff K) :=
  ⟨z.val, mem_Z2_iff.mpr ⟨z.val.continuous, fun g h t =>
    (add_comm _ _).trans (z.property g h t)⟩⟩

theorem tauBrauerEquiv_mk {K : Type} [Field K]
    (z : twoCocycles Gal(SeparableClosure K/K) (Brauer.Scalars K)) :
    tauBrauerEquiv K (QuotientAddGroup.mk' _ z) =
      unitsRepH2Equiv K (H2pi _ _ (tauScalarCocycle z)) := by
  obtain ⟨E, c, rfl⟩ := exists_inflated_cocycle z
  rw [← inflation_project, tauBrauerEquiv_inflation]
  change relBrInfl K E E.val (groupCohomology.H2π _ c) = _
  refine (relBrInfl_H2π K E E.val c).trans ?_
  apply congrArg (unitsRepH2Equiv K)
  apply congrArg (H2pi _ _)
  apply Subtype.ext
  funext ⟨g, h⟩
  refine (relBrCocycle_apply K E E.val c g h).trans ?_
  rw [E.toIntermediateField.restrictNormalHom_val]
  rfl

end
end Fpt.MilneTate.BrauerLocal
