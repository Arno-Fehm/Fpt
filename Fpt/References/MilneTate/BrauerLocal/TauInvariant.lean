import Fpt.References.MilneTate.BrauerLocal.PlaceValuation
import Fpt.References.MilneTate.BrauerLocal.TauComparison
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Invariant

/-! The Frobenius-normalized invariant on continuous field-unit cohomology. -/
namespace Fpt.MilneTate.BrauerLocal
open Fpt.PoonenStoll Fpt.CompletedPlace
open Fpt.MilneTate.BrauerStage TauCeti TauCeti.ClassFieldTheory
noncomputable section

/-- Local invariant on Fpt's continuous cohomological Brauer group. -/
def invariant (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Brauer.Group K ≃+ AddCircle (1 : ℚ) :=
  (tauBrauerEquiv K).trans (invMap K)

theorem invariant_inflation (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (E : Stage K) (x : finiteHTwo E) :
    invariant K (inflation E x) = invMap K (relBrInfl K E E.val x) :=
  congrArg (invMap K) (tauBrauerEquiv_inflation K E x)

/-- On each unramified layer the invariant is normalized by arithmetic
Frobenius and the valuation, as in the local invariant theorem. -/
theorem invariant_unramified (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (E : Stage K) [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [ValuativeExtension K E] [IsUnramified K E]
    (x : finiteHTwo E) :
    invariant K (inflation E x) = unramifiedInv K E x :=
  (invariant_inflation K E x).trans (invMap_relBrInfl E.toIntermediateField x)

/-- The invariant for every completion of the rational function field,
including the place at infinity. -/
def placeInvariant {k : Type} [Field k] [Finite k] (p : Place k) :
    Brauer.Group (FieldAt p) ≃+ AddCircle (1 : ℚ) := by
  letI := placeValuativeRel p
  letI := placeIsLocalField p
  exact invariant (FieldAt p)

end
end Fpt.MilneTate.BrauerLocal
