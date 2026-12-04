import Fpt.References.PoonenStoll.FiniteSupportUnits
import Fpt.References.BrauerReciprocity.EmbeddedStages
import Fpt.References.PoonenStoll.FunctionRestriction

/-! A finite-stage unit test for a local scalar-valued torsor class.  It
applies to the actual transport of functions, using the same prolongation
for restriction of the Galois action and extension of the coefficients. -/
namespace Fpt.PoonenStoll.EllipticFunction
open Fpt.Kummer Fpt.EllipticGalois Fpt.PoonenStoll.Connecting
open Fpt.MilneTate.BrauerStage Fpt.BrauerReciprocity ValuativeRel TauCeti
noncomputable section
set_option maxHeartbeats 1500000
attribute [local instance] Classical.decEq
variable {K L F : Type} [Field K] [Field L] [Field F] [Algebra (SeparableClosure K) F]
  [Algebra K L] [Algebra K (SeparableClosure L)] [IsScalarTower K L (SeparableClosure L)]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
variable (j : SeparableClosure K →ₐ[K] SeparableClosure L) (ρ : Brauer.FunctionFieldAction K F)
  (W : WeierstrassCurve L) [W.IsElliptic]
variable (z : cocycles Gal(SeparableClosure L/L) (Points W (SeparableClosure L)))
  (T : Brauer.FunctionTransport j ρ (torsorFunctionFieldAction W z))

theorem transport_eq_zero_of_angular_unit_values
    (c : twoCocycles Gal(SeparableClosure K/K) ρ.Functions)
    (hc : T.onHTwo (QuotientAddGroup.mk' _ c) ∈ (torsorFunctionFieldAction W z).constantHTwo.range)
    (E : Stage K) (Y : Gal(E/K) → Gal(E/K) → ρ.Functions)
    (fac : ∀ g h : Gal(SeparableClosure K/K), Y (res E g) (res E h) = c.val (g,h))
    (U : Stage L) [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [ValuativeExtension L U] [IsUnramified L U]
    (inside : E.toIntermediateField.map j ≤ U.toIntermediateField.restrictScalars K)
    (P : Points W (SeparableClosure L)) (hP : Divisor.IsFixedPoint z P)
    (units : ∀ g h (a : Uˣ), (a.val : SeparableClosure L) =
      (atTorsorPoint W z P (T.onFunctions (Y g h))).toMul.val → valuation U a.val = 1) :
    T.onHTwo (QuotientAddGroup.mk' _ c) = 0 := by
  let c' := mapTwoCocycles (Brauer.restrictAut j) T.onFunctions continuous_of_discreteTopology
    T.onFunctions_equivariant c
  apply class_eq_zero_of_angular_eq_zero W z P hP c' hc
  let r := stageRestriction j E U inside
  let y (g h : Gal(U/L)) := atTorsorPoint W z P (T.onFunctions (Y (r g) (r h)))
  have hr (g : Gal(SeparableClosure L/L)) : r (res U g) = res E (Brauer.restrictAut j g) := by
    apply stageRestriction_res
    let := j.toAlgebra
    exact Kummer.restrictGalois_apply K L (SeparableClosure K) (SeparableClosure L) g
  apply Brauer.class_eq_zero_of_unramified_factor U _ y
  · intro g h
    change atTorsorPoint W z P (T.onFunctions (Y (r (res U g)) (r (res U h)))) =
      atTorsorPoint W z P (T.onFunctions (c.val (Brauer.restrictAut j g,Brauer.restrictAut j h)))
    rw [hr,hr,fac]
  · exact fun g h => units (r g) (r h)

end
end Fpt.PoonenStoll.EllipticFunction
