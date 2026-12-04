import Fpt.References.MilneTate.BrauerLocal.FiniteComparison
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Basic

/-! The finite-layer comparison between Fpt's continuous cochains and
TauCeti's cohomological Brauer group. -/
namespace Fpt.MilneTate.BrauerLocal
open Fpt.PoonenStoll Fpt.MilneTate.BrauerStage
open TauCeti.ClassFieldTheory
noncomputable section
set_option maxHeartbeats 1500000
variable (K : Type) [Field K]

private def stageMap (E : Stage K) : finiteHTwo E →+ Br K :=
  relBrInfl K E E.val

private theorem stageMap_compatible {E J : Stage K} (h : E ≤ J) (x : finiteHTwo E) :
    stageMap K J ((transition h).onClasses x) = stageMap K E x := by
  letI : Algebra E J := (IntermediateField.inclusion h).toAlgebra
  letI : IsScalarTower K E J := IsScalarTower.of_algebraMap_eq' rfl
  have hφ : ClassFieldTower.Cohomology.finiteGaloisTowerUnitsInflationRepHom K E J =
      TauCeti.unitsInflationHom K E J := by
    ext a
    rfl
  change relBrInfl K J J.val
    (groupCohomology.map (AlgEquiv.restrictNormalHom E)
      (ClassFieldTower.Cohomology.finiteGaloisTowerUnitsInflationRepHom K E J) 2 x) = _
  rw [hφ]
  have he : J.val.comp (IsScalarTower.toAlgHom K E J) = E.val := AlgHom.ext fun _ => rfl
  exact (relBrInfl_map K E J J.val x).trans (congrArg (fun σ => relBrInfl K E σ x) he)

private theorem stageMap_cover (b : Br K) : ∃ E x, stageMap K E x = b := by
  obtain ⟨E, hfinite, hnormal, x, hx⟩ := exists_relBrInfl_eq b
  letI := hfinite
  letI := hnormal
  letI : Algebra.IsSeparable K E := Algebra.isSeparable_tower_bot_of_isSeparable K E (SeparableClosure K)
  let J : Stage K := { toIntermediateField := E, finiteDimensional := hfinite,
                       isGalois := { to_isSeparable := inferInstance, to_normal := hnormal } }
  exact ⟨J, x, hx⟩

/-- The two continuous Brauer groups agree by the identity on every
ordinary finite relative Galois cohomology group. -/
def tauBrauerEquiv : Brauer.Group K ≃+ Br K :=
  equivOfFiniteInflation (stageMap K) (stageMap_compatible K)
    (fun E => relBrInfl_injective K E E.val) (stageMap_cover K)

theorem tauBrauerEquiv_inflation (E : Stage K) (x : finiteHTwo E) :
    tauBrauerEquiv K (inflation E x) = relBrInfl K E E.val x :=
  equivOfFiniteInflation_apply _ _ _ _ E x

end
end Fpt.MilneTate.BrauerLocal
