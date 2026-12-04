import Fpt.References.PoonenStoll.GlobalChartModels
import Fpt.References.PoonenStoll.ChartResidueValue
import Fpt.References.PoonenStoll.FiniteSupportFixedChart

/-! A finite collection of nonzero global chart functions has simultaneous
unit values at a rational point of the completed torsor at almost all places. -/
namespace Fpt.PoonenStoll.HomogeneousSpace
open Fpt.CharThree Fpt.CompletedPlace GeometricModel EllipticFunction IsLocalRing Polynomial Filter
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
variable {k ι : Type} [Field k] [CharP k 3] [Finite k] [Fintype ι] {a b : RatFunc k}

theorem eventually_fixed_chart_units (ha : a ≠ 0) (x : shaGroup a b)
    (A B : ι → (SeparableClosure (RatFunc k))[X]) (nonzero : ∀ i, A i ≠ 0 ∨ B i ≠ 0) :
    ∀ᶠ p : Place k in cofinite, ∃ (r t : SeparableClosure (FieldAt p))
      (H : (GeometricModel.geometricCurve p a b).toAffine.Nonsingular r t),
      Divisor.IsFixedPoint (Divisor.localPointCocycle a b (representative a b x) p) (.some r t H) ∧
      ∀ i, IsGeometricUnit p (((A i).map (chartEmbedding (inclusion p))).eval r +
        t * ((B i).map (chartEmbedding (inclusion p))).eval r) := by
  have models : ∀ᶠ p : Place k in cofinite, p.val a = 1 ∧ p.val b ≤ 1 :=
    mem_cofinite.mpr (finite_bad_models a b ha)
  let bound := 4 * (2 * (∑ i, max (2 * (A i).natDegree) (3 + 2 * (B i).natDegree)) + 2)
  filter_upwards [models, eventually_chart_models (k := k) A, eventually_chart_models (k := k) B,
    eventually_large_residue (k := k) bound] with p good hA hB large
  obtain ⟨PA, hPA⟩ := hA
  obtain ⟨PB, hPB⟩ := hB
  let ρ := residue (geometricValue p).valuationSubring
  let Ar i := (PA i).map ρ
  let Br i := (PB i).map ρ
  have nz (i) : Ar i ≠ 0 ∨ Br i ≠ 0 :=
    (nonzero i).imp (hPA i).2.1.mpr (hPB i).2.1.mpr
  have room : 4 * (2 * (∑ i, max (2 * (Ar i).natDegree) (3 + 2 * (Br i).natDegree)) + 2) ≤
      Nat.card (ResidueField (localValue p).valuationSubring) := by
    simpa only [Ar, Br, ρ, fun i => (hPA i).2.2, fun i => (hPB i).2.2] using large
  obtain ⟨X, Y, H, fixed, values⟩ := exists_sha_fixed_chart_point (p := p) (a := a) (b := b) ha x
    good.1 good.2 Ar Br nz room
  refine ⟨X, Y, H, fixed, fun i => ?_⟩
  have unit := chart_value_unit (geometricValue p) (PA i) (PB i) X Y (values i)
  rw [(hPA i).1, (hPB i).1] at unit
  exact unit

end
end Fpt.PoonenStoll.HomogeneousSpace
