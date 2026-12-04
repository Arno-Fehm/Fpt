import Fpt.References.PoonenStoll.MillerBoundary
import Fpt.References.PoonenStoll.ChordIdeals
import Fpt.References.MilneCasselsTate.ThetaMillerSquare

/-! For a two-torsion-valued second argument of the homogeneous-space
pairing, its doubled function cocycle is the differential of the explicit
theta sections. This holds for every first torsor. -/

namespace Fpt.MilneCasselsTate.Theta
open Fpt.Kummer Fpt.PoonenStoll Fpt.PoonenStoll.Divisor Fpt.PoonenStoll.Connecting
open Fpt.PoonenStoll.PrincipalDivisors Fpt.PoonenStoll.HomogeneousSpace
open Fpt.EllipticGalois WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1300000
attribute [local instance] Classical.decEq

section Divisor
variable {G A : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A] (z : cocycles G A)

theorem double_chord_lift (P : torsionTwo A) :
    (chord z P.val P.val).val = (2:ℕ) • chartLift z P.val := by
  have hp : P.val+P.val=0 := by simpa only [two_nsmul] using (show 2 • P.val=0 from P.property)
  apply Subtype.ext
  change point z P.val + point z P.val - point z (P.val+P.val) - point z 0 = 2 • (point z P.val-point z 0)
  rw [hp,two_nsmul]
  abel

theorem twice_chartLiftBoundary (w : torsionTwo (cocycles G A)) (g h : G) :
    let u := torsionCocyclesEquiv G A w
    chord z (u.val g).val (u.val g).val +
        kernelSmul (abelMap z) (abelMap_equivariant z) g (chord z (u.val h).val (u.val h).val) -
        chord z (u.val (g*h)).val (u.val (g*h)).val =
      (2:ℕ) • (⟨(chartLiftBoundary z w.val).val.val (g,h),
        (chartLiftBoundary z w.val).property g h⟩ : (abelMap z).ker) := by
  let u := torsionCocyclesEquiv G A w
  apply Subtype.ext
  change (chord z (u.val g).val (u.val g).val).val + g • (chord z (u.val h).val (u.val h).val).val -
    (chord z (u.val (g*h)).val (u.val (g*h)).val).val =
      2 • (chartLift z (u.val g).val + g • chartLift z (u.val h).val - chartLift z (u.val (g*h)).val)
  rw [double_chord_lift,double_chord_lift,double_chord_lift,nsmul_sub,nsmul_add]
  simp only [two_nsmul,smul_add]

theorem map_twice_chartBoundary {B : Type*} [AddCommGroup B] [DistribMulAction G B]
    (j : (abelMap z).ker →+ B)
    (eqv : ∀ (g : G) d, j (kernelSmul (abelMap z) (abelMap_equivariant z) g d) = g • j d)
    (w : torsionTwo (cocycles G A)) (g h : G) :
    2 • j ⟨(chartLiftBoundary z w.val).val.val (g,h),(chartLiftBoundary z w.val).property g h⟩ =
      j (chord z (w.val.val g) (w.val.val g)) + g • j (chord z (w.val.val h) (w.val.val h)) -
        j (chord z (w.val.val (g*h)) (w.val.val (g*h))) := by
  have eq := congrArg j (twice_chartLiftBoundary z w g h)
  have val_eq (i : G) : ((torsionCocyclesEquiv G A w).val i).val = w.val.val i := rfl
  simpa only [map_sub,map_add,map_nsmul,eqv,val_eq] using eq.symm

end Divisor

section Elliptic
variable {K : Type} [Field K] {W : WeierstrassCurve K}
local notation "G" => Gal(SeparableClosure K/K)
local notation "V" => geometricCurve W
local notation "A" => Points W (SeparableClosure K)
variable {z : cocycles Gal(SeparableClosure K/K) (Points W (SeparableClosure K))}
  (t : TorsorCoordinates W z)

private theorem diagonal_model {L : Type} [Field L] [dec : DecidableEq L] (E : WeierstrassCurve L)
    (P : torsionTwo E.toAffine.Point) : millerFunction E.toAffine P.val P.val = sectionUnit E P.val := by
  have h : dec=Classical.decEq L := Subsingleton.elim _ _
  subst dec
  exact miller_diagonal E P

private theorem doubled_lift_function (P : torsionTwo A) :
    divisorFunction W z t.functions (chord z P.val P.val) =
      t.functions.modConstants (Additive.ofMul (sectionUnit V P.val)) := by
  exact (miller_chord t P.val P.val).trans
    (congrArg (fun u : (V).FunctionFieldˣ => t.functions.modConstants (Additive.ofMul u))
      (@diagonal_model (SeparableClosure K) inferInstance inferInstance (W.map (algebraMap K (SeparableClosure K))) P))

def sectionCochain (w : torsionTwo (cocycles G A)) : C(G,t.functions.Functions) := by
  let s : A → t.functions.Functions := fun P => Additive.ofMul (sectionUnit V P)
  exact ⟨fun g => s (w.val.val g), (show Continuous s from continuous_of_discreteTopology).comp w.val.property.1⟩

/-- Twice the explicit Miller representative for the second 2-Selmer
class, as an equality before taking H². -/
theorem twice_millerBoundary (w : torsionTwo (cocycles G A)) :
    2 • millerBoundaryCocycle t w.val =
      differential ⟨fun g => t.functions.modConstants (sectionCochain t w g),
        continuous_of_discreteTopology.comp (sectionCochain t w).continuous⟩ := by
  apply Subtype.ext; apply ContinuousMap.ext; rintro ⟨g,h⟩
  let u := torsionCocyclesEquiv G A w
  exact (map_twice_chartBoundary z _ t.on_principal w g h).trans <|
    congrArg₂ (·-·) (congrArg₂ (·+·) (doubled_lift_function t (u.val g))
      (congrArg (g • ·) (doubled_lift_function t (u.val h)))) (doubled_lift_function t (u.val (g*h)))

end Elliptic
end
end Fpt.MilneCasselsTate.Theta
