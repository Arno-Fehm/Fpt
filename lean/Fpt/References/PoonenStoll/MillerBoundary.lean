import Fpt.References.PoonenStoll.HomogeneousSpace
import Fpt.References.PoonenStoll.ProductMiller

/-! An explicit representative of the homogeneous-space function boundary.
The lift of the second cocycle w on the first torsor z sends g to
[w(g)]−[O]. Its differential is a difference of two chord divisors.
Consequently one quotient of normalized Miller functions gives the
function-class two-cocycle at each pair of Galois elements. -/

namespace Fpt.PoonenStoll.Divisor
open Fpt.Kummer Connecting
noncomputable section
variable {G A : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A] (z w : cocycles G A)

def chartLift (P : A) : degreeZero z :=
  ⟨point z P-point z 0, by change degree z (_-_) = 0; simp⟩

def chartLiftCochain : C(G,degreeZero z) :=
  ⟨fun g => chartLift z (w.val g), (continuous_of_discreteTopology (f:=chartLift z)).comp w.property.1⟩

theorem chartLift_projects (g : G) : abelMap z (chartLiftCochain z w g) = w.val g := by
  change abelSum z (point z (w.val g) - point z 0) = w.val g
  simp

def chartLiftBoundary : kernelTwo G (abelMap z) :=
  liftDefect (abelMap z) (abelMap_equivariant z) w _ (chartLift_projects z w)

theorem chartLiftBoundary_apply (g h : G) :
    (⟨(chartLiftBoundary z w).val.val (g,h), (chartLiftBoundary z w).property g h⟩ : (abelMap z).ker) =
      chord z (w.val g) (g • w.val h) - chord z (z.val g) (g • w.val h) := by
  apply Subtype.ext; apply Subtype.ext
  change (point z (w.val g)-point z 0) + g • (point z (w.val h)-point z 0) - (point z (w.val (g*h))-point z 0) =
    (point z (w.val g)+point z (g • w.val h)-point z (w.val g+g • w.val h)-point z 0) -
      (point z (z.val g)+point z (g • w.val h)-point z (z.val g+g • w.val h)-point z 0)
  rw [smul_sub,smul_point,smul_point,smul_zero,add_zero,w.property.2]
  abel

theorem ellipticBoundary_chart : ellipticBoundary z (QuotientAddGroup.mk' _ w) =
    QuotientAddGroup.mk' _ (chartLiftBoundary z w) :=
  connectingCocycles_eq _ _ _ w _ (chartLift_projects z w)

end
end Fpt.PoonenStoll.Divisor

namespace Fpt.PoonenStoll.HomogeneousSpace
open Fpt.Kummer Fpt.EllipticGalois Connecting Divisor PrincipalDivisors
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1300000
attribute [local instance] Classical.decEq
private theorem chord_explicit {L : Type*} [Field L] [DecidableEq L] (U : WeierstrassCurve.Affine L)
    (P Q : U.Point) (D : (FreeAbelianGroup.lift (id : U.Point → U.Point)).ker)
    (hd : D.val = FreeAbelianGroup.of P + FreeAbelianGroup.of Q - FreeAbelianGroup.of (P+Q) - FreeAbelianGroup.of 0) :
    (functionClass U D).toMul = QuotientGroup.mk (millerFunction U P Q) := by
  have hr : (functionClass U D).toMul = QuotientGroup.mk (chordFunction U P Q) := by
    apply (functionClass_eq_mk U _ _).mpr
    rw [hd]
    simp only [divisorIdeal,map_sub,map_add,FreeAbelianGroup.lift_apply_of]
    exact (div_one _).trans (chordFunction_ideal U P Q)
  exact hr.trans (mk_rigidify U (QuotientGroup.mk (chordFunction U P Q))).symm

variable {K : Type} [Field K] {W : WeierstrassCurve K}
local notation "G" => Gal(SeparableClosure K/K)
local notation "V" => geometricCurve W
variable {z : cocycles Gal(SeparableClosure K/K) (Points W (SeparableClosure K))}
  (t : TorsorCoordinates W z) (w : cocycles Gal(SeparableClosure K/K) (Points W (SeparableClosure K)))

/-- A representative of the actual function boundary in H². -/
def millerBoundaryCocycle : twoCocycles G t.functions.Classes :=
  mapKernelCocycles (abelMap z) (abelMap_equivariant z) (divisorFunction W z t.functions)
    continuous_of_discreteTopology t.on_principal (chartLiftBoundary z w)

theorem millerBoundary_class : functionBoundary t (QuotientAddGroup.mk' _ w) =
    QuotientAddGroup.mk' _ (millerBoundaryCocycle t w) := by
  change (mapKernelCoeffs _ _ _ _ _) (ellipticBoundary z (QuotientAddGroup.mk' _ w)) = _
  rw [ellipticBoundary_chart]
  rfl

theorem miller_chord (P Q : Points W (SeparableClosure K)) :
    divisorFunction W z t.functions (chord z P Q) =
      t.functions.modConstants (Additive.ofMul (millerFunction V P Q)) := by
  apply congrArg Additive.ofMul
  exact chord_explicit V P Q _ rfl

theorem millerBoundary_apply (g h : G) :
    (millerBoundaryCocycle t w).val (g,h) = t.functions.modConstants
      (Additive.ofMul (millerFunction V (w.val g) (g • w.val h) / millerFunction V (z.val g) (g • w.val h))) := by
  change divisorFunction W z t.functions
      (⟨(chartLiftBoundary z w).val.val (g,h),(chartLiftBoundary z w).property g h⟩ : (abelMap z).ker) = _
  rw [chartLiftBoundary_apply,map_sub,miller_chord,miller_chord]
  exact (t.functions.modConstants.map_sub _ _).symm

end
end Fpt.PoonenStoll.HomogeneousSpace
