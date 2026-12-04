import Fpt.References.PoonenStoll.AngularDivisionFiber
import Fpt.References.PoonenStoll.BoundaryNaturality
import Fpt.References.PoonenStoll.MillerBoundary
import Fpt.Section03.General.TorsionCohomology

/-! Pullback of the homogeneous-space divisor boundary along the doubled
torsor. The local fibre of this map identifies the Kummer cocycle of a half. -/
namespace Fpt.PoonenStoll.Divisor
open Fpt.Kummer Connecting
noncomputable section

variable {G A : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A]

variable (twice : Function.Surjective (nsmulAddMonoidHom (α := A) 2))
  (four : Nat.card (torsionTwo A) = 4) (z : cocycles G A)

/-- Pullback from the doubled torsor is a map of Abel presentations with
multiplication by two on divisor classes. -/
def divisionPresentation : PresentationMap G G (abelMap (2 • z)) (abelMap z) where
  group := MonoidHom.id G
  group_continuous := continuous_id
  divisors := divisionPullbackDegreeZero twice four z
  divisors_continuous := continuous_of_discreteTopology
  divisors_equivariant := divisionPullbackDegreeZero_equivariant twice four z
  classes := nsmulAddMonoidHom 2
  classes_continuous := continuous_of_discreteTopology
  classes_equivariant g a := by
    change 2 • (g • a) = g • (2 • a)
    exact smul_comm (2 : ℕ) g a
  commutes := abelMap_divisionPullbackDegreeZero twice four z

/-- The pulled Picard obstruction of a class killed by two vanishes. -/
theorem divisionPullback_ellipticBoundary_eq_zero (x : continuousHOne G A)
    (killed : (2 : ℕ) • x = 0) :
    (divisionPresentation twice four z).onKernelHTwo
      (abelMap_equivariant (2 • z)) (abelMap_equivariant z)
      (ellipticBoundary (2 • z) x) = 0 := by
  let m := divisionPresentation twice four z
  have onHOne : m.onHOne x = 2 • x := by
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary G A).range x
    have cochain : m.onCocycles w = 2 • w := Subtype.ext (funext fun _ => rfl)
    change QuotientAddGroup.mk' _ (m.onCocycles w) = _
    rw [cochain, map_nsmul]
  change m.onKernelHTwo _ _ (ellipticBoundary (2 • z) x) = 0
  rw [m.connecting_natural (abelMap_equivariant (2 • z)) (abelMap_equivariant z)
    (abelMap_surjective (2 • z)) (abelMap_surjective z), onHOne, killed, map_zero]

/-- For a pointwise two-torsion cocycle, pull back its chart lift to a
principal divisor cochain on the half-torsor. -/
def divisionPullbackChartPrimitive (w : cocycles G A) (killed : ∀ g, 2 • w.val g = 0) :
    kernelOne G (abelMap z) :=
  ⟨⟨fun g => divisionPullbackDegreeZero twice four z (chartLiftCochain (2 • z) w g),
      (continuous_of_discreteTopology : Continuous (divisionPullbackDegreeZero twice four z)).comp
        (chartLiftCochain (2 • z) w).continuous⟩, fun g => by
    change abelMap z (divisionPullbackDegreeZero twice four z (chartLiftCochain (2 • z) w g)) = 0
    rw [abelMap_divisionPullbackDegreeZero, chartLift_projects, killed]⟩

/-- The pulled chart boundary is the differential of the explicit
principal divisor cochain. -/
theorem divisionPullback_chartLiftBoundary (w : cocycles G A)
    (killed : ∀ g, 2 • w.val g = 0) :
    (divisionPresentation twice four z).onKernelTwo (chartLiftBoundary (2 • z) w) =
      kernelDifferential (abelMap z) (abelMap_equivariant z)
        (divisionPullbackChartPrimitive twice four z w killed) := by
  apply Subtype.ext
  apply Subtype.ext
  apply ContinuousMap.ext
  rintro ⟨g, h⟩
  let p := divisionPullbackDegreeZero twice four z
  let f := chartLiftCochain (2 • z) w
  change p (f g + g • f h - f (g * h)) = p (f g) + g • p (f h) - p (f (g * h))
  rw [map_sub, map_add]
  exact congrArg (fun D => p (f g) + D - p (f (g * h)))
    (divisionPullbackDegreeZero_equivariant twice four z g (f h))

variable {P Q : A}

/-- Choosing a geometric half Q of a fixed point P on the doubled torsor
represents the half-torsor by a cocycle with values killed by two. -/
def localHalfCocycle (fixed : IsFixedPoint (2 • z) P) (hQ : 2 • Q = P) :
    torsionTwo (cocycles G A) :=
  ⟨z + coboundary G A Q, Subtype.ext (funext fun g => by
    have hP : 2 • z.val g + g • P = P := fixed g
    have hg : 2 • (g • Q) = g • P := by rw [← smul_comm g (2 : ℕ), hQ]
    change 2 • (z.val g + (g • Q - Q)) = 0
    rw [nsmul_add, nsmul_sub, hg, hQ, ← add_sub_assoc, hP, sub_self])⟩

/-- The selected two-torsion cocycle forgets to the given half class. -/
theorem forget_localHalfCocycle (fixed : IsFixedPoint (2 • z) P) (hQ : 2 • Q = P) :
    forget (coboundary G A) (QuotientAddGroup.mk' _ (localHalfCocycle z fixed hQ)) =
      QuotientAddGroup.mk' _ z := by
  rw [forget_mk]
  change QuotientAddGroup.mk' _ (z + coboundary G A Q) = _
  have zero : QuotientAddGroup.mk' (coboundary G A).range (coboundary G A Q) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨Q, rfl⟩
  rw [map_add, zero, add_zero]

/-- In the fibre over P, the coordinate Q + T transforms by the actual
two-torsion cocycle of the half and the ordinary action on T. -/
theorem localHalfCocycle_fibre_action (fixed : IsFixedPoint (2 • z) P) (hQ : 2 • Q = P)
    (g : G) (T : torsionTwo A) :
    z.val g + g • (Q + T.val) =
      Q + (((torsionCocyclesEquiv G A (localHalfCocycle z fixed hQ)).val g).val + g • T.val) := by
  change z.val g + g • (Q + T.val) = Q + ((z.val g + (g • Q - Q)) + g • T.val)
  rw [smul_add]
  abel

end
end Fpt.PoonenStoll.Divisor
