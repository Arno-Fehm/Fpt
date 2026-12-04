import Fpt.References.MilneTate.CupSplitKummerNormalized
import Fpt.References.MilneTate.CupSplitKummerClasses
import Fpt.References.MilneTate.CupSplitWeil
import Fpt.References.MilneTate.CupAlternating
import Fpt.References.MilneTate.SplitSymbols

/-! Isotropy of the actual Kummer image on a split cubic, with the
elliptic cup valued in the cohomological Brauer group. -/

namespace Fpt.MilneTate.SplitKummer
open WeierstrassCurve WeierstrassCurve.Affine Fpt.Kummer Fpt.MilneLocalEuler Fpt.EllipticGalois
open Fpt.MilneLocalEuler.Shapiro Fpt.PoonenStoll Fpt.PoonenStoll.Connecting
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [CharP K 3]
local notation "Ks" => SeparableClosure K
local notation "G" => Gal(Ks/K)
local notation "i" => algebraMap K Ks
private local instance two_ne_zero : NeZero (2:Ks) :=
  ⟨fun h => by have := (CharP.cast_eq_zero_iff Ks 3 2).mp h; omega⟩

variable {E : WeierstrassCurve K} [E.IsElliptic]

private theorem root_nonzero {r s t : K} (hw : E=model r s t) : geometricRoot hw ≠ 0 :=
  fun h => Point.some_ne_zero (root_nonsingular hw) (congrArg Subtype.val h)

private theorem root_ne {r s t r' s' t' : K} (hw : E=model r s t) (hw' : E=model r' s' t') (hr : r≠r') :
    geometricRoot hw ≠ geometricRoot hw' :=
  fun h => hr ((algebraMap K Ks).injective (Point.some.inj (congrArg Subtype.val h)).1)

private theorem root_fixed {r s t : K} (hw : E=model r s t) (g : G) : g • geometricRoot hw = geometricRoot hw := by
  apply Subtype.ext
  change Point.some (g (i r)) (g 0) _ = Point.some (i r) 0 _
  exact (Point.some.injEq ..).mpr ⟨g.commutes r,map_zero g⟩

private def coordChar {r s t : K} (hrs : r ≠ s) (hrt : r ≠ t) (X : K) : Character G :=
  Additive.ofMul (quadraticCharacterMap (S:=Ks) (SplitSymbols.coordinateUnit hrs hrt X))

private theorem coordinate_character {r s t : K} (hw : E=model r s t)
    (hrs : r≠s) (hrt : r≠t) (hst : s≠t) {c : HOneTwo (geometricCoboundary E)}
    (p : HalfRepresentative E c) (g : G) :
    ((coordChar hrs hrt p.X).toMul g).toAdd = weilRootBit hw ((torsionCocyclesEquiv G (Points E Ks) p.cocycle).val g) :=
  squareClass_Weil_normalized hw hrs hrt hst p.halfPoint p.nonzeroY p.cocycle p.coboundary
    p.X p.double_x (SplitSymbols.coordinateUnit hrs hrt p.X) rfl g

theorem cup_zero_of_distinct_abscissas {r s t : K} (hw : E=model r s t) (hrs : r≠s) (hrt : r≠t) (hst : s≠t)
    {c c' : HOneTwo (geometricCoboundary E)} (p : HalfRepresentative E c) (q : HalfRepresentative E c')
    (hx : p.X≠q.X) : ellipticBrauerCup E c c' = 0 := by
  let : IsAddKleinFour (GeometricTwo E) := geometricKlein E
  have wt := hw.trans (model_cycle r s t)
  have ws := wt.trans (model_cycle t r s)
  let a := geometricRoot hw
  let b := geometricRoot ws
  let d := geometricRoot wt
  have covers (v : GeometricTwo E) : v=0 ∨ v=a ∨ v=b ∨ v=d := by
    rcases torsion_cases (model_geometric hw) (root_nonsingular hw) (root_nonsingular ws)
      (root_nonsingular wt) v with h | h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
  let z := torsionCocyclesEquiv G (Points E Ks) p.cocycle
  let w := torsionCocyclesEquiv G (Points E Ks) q.cocycle
  have cup := weilCup_as_three_characters a b d (root_nonzero hw) (root_nonzero ws) (root_nonzero wt)
    (root_ne hw ws hrs) (root_ne hw wt hrt) (root_ne ws wt hst) covers
    (root_fixed hw) (root_fixed ws) (root_fixed wt) z w
    (coordChar hrs hrt p.X) (coordChar hst hrs.symm p.X) (coordChar hrt.symm hst.symm p.X)
    (coordChar hrs hrt q.X) (coordChar hst hrs.symm q.X) (coordChar hrt.symm hst.symm q.X)
    (fun g => ⟨coordinate_character hw hrs hrt hst p g,coordinate_character ws hst hrs.symm hrt.symm p g,
      coordinate_character wt hrt.symm hst.symm hrs p g⟩)
    (fun g => ⟨coordinate_character hw hrs hrt hst q g,coordinate_character ws hst hrs.symm hrt.symm q g,
      coordinate_character wt hrt.symm hst.symm hrs q g⟩)
  have cls : ellipticBrauerCup E c c' = signToBrauer K (cup11 (weilTwo (GeometricTwo E))
      weilTwo_equivariant (QuotientAddGroup.mk' _ z) (QuotientAddGroup.mk' _ w)) := by
    rw [←p.class_eq,←q.class_eq]
    change signToBrauer K (ellipticCup E _ _) = _
    simp only [ellipticCup,dif_pos (inferInstance : E.IsElliptic)]
    rfl
  rw [cls,cup,map_add,map_add]
  exact SplitSymbols.sum_coordinate_cups hrs hrt hst hx.symm (q.equation hw) (p.equation hw)

theorem split_kummer_isotropic {r s t : K} (hw : E=model r s t) (hrs : r≠s) (hrt : r≠t) (hst : s≠t)
    {c c' : HOneTwo (geometricCoboundary E)} (hc : forget (geometricCoboundary E) c=0)
    (hc' : forget (geometricCoboundary E) c'=0) : ellipticBrauerCup E c c' = 0 := by
  classical
  by_cases a : c=0
  · simp [a]
  by_cases b : c'=0
  · simp [b]
  obtain ⟨p⟩ := exists_halfRepresentative hw hc a
  obtain ⟨q⟩ := exists_halfRepresentative hw hc' b
  by_cases hx : p.X=q.X
  · rw [p.class_eq_of_abscissa q hx]
    change signToBrauer K (ellipticCup E c' c') = 0
    rw [ellipticCup_alternating,map_zero]
  · exact cup_zero_of_distinct_abscissas hw hrs hrt hst p q hx

end
end Fpt.MilneTate.SplitKummer
