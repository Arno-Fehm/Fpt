import Fpt.References.MilneTate.CupSplitKummerCharacters

/-! Comparison with the normalized x−r coordinate, also when the
rational point is the branch point (r,0). At that point its coordinate
is (r−s)(r−t). The other two characters multiply to this one because
the other two nonidentity points of order two add to (r,0). -/

namespace Fpt.MilneTate.SplitKummer
open WeierstrassCurve WeierstrassCurve.Affine Fpt.Kummer Fpt.MilneLocalEuler Fpt.EllipticGalois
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

theorem model_geometric {E : WeierstrassCurve K} {r s t : K} (hw : E=model r s t) :
    E.map i = model (i r) (i s) (i t) :=
  (congrArg (fun W : WeierstrassCurve K => W.map i) hw).trans (model_map i r s t)

theorem root_nonsingular {E : WeierstrassCurve K} [E.IsElliptic] {r s t : K} (hw : E=model r s t) :
    (E.map i).toAffine.Nonsingular (i r) 0 := by
  apply (E.map i).toAffine.equation_iff_nonsingular.mp
  rw [model_geometric hw,equation]
  simp

def geometricRoot {E : WeierstrassCurve K} [E.IsElliptic] {r s t : K} (hw : E=model r s t) :
    GeometricTwo E :=
  rootTorsion (model_geometric hw) (root_nonsingular hw)

def weilRootBit {E : WeierstrassCurve K} [E.IsElliptic] {r s t : K} (hw : E=model r s t)
    (v : GeometricTwo E) : ZMod 2 := by
  let : IsAddKleinFour (GeometricTwo E) := geometricKlein E
  exact weilTwo (GeometricTwo E) v (geometricRoot hw)

theorem squareClass_Weil_normalized {E : WeierstrassCurve K} [E.IsElliptic] {r s t : K}
    (hw : E=model r s t) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    {x y : Ks} (h : (E.map i).toAffine.Nonsingular x y) (hy : y ≠ 0)
    (z : torsionTwo (cocycles G (Points E Ks))) (hz : z.val=geometricCoboundary E (.some x y h))
    (X : K) (hX : xValue (E.map i) (2 • .some x y h) = i X) (a : Kˣ)
    (ha : (a:K) = if X=r then (r-s)*(r-t) else X-r) (σ : G) :
    ((quadraticCharacterMap (S:=Ks) a) σ).toAdd = weilRootBit hw ((torsionCocyclesEquiv G (Points E Ks) z).val σ) := by
  classical
  let : IsAddKleinFour (GeometricTwo E) := geometricKlein E
  let v := (torsionCocyclesEquiv G (Points E Ks) z).val σ
  have ws := hw.trans (model_swap r s t)
  have wt := hw.trans (model_cycle r s t)
  have hr := root_nonsingular hw
  have hs := root_nonsingular ws
  have ht := root_nonsingular wt
  by_cases eq : X=r
  · subst X
    let b := Units.mk0 (r-s) (sub_ne_zero.mpr hrs)
    let c := Units.mk0 (r-t) (sub_ne_zero.mpr hrt)
    have aeq : a=b*c := Units.ext (by change (a:K)=(r-s)*(r-t); simpa only [ite_true] using ha)
    have hb : ((quadraticCharacterMap (S:=Ks) b) σ).toAdd = weilRootBit ws v :=
      squareClass_Weil E s r t ws (Ne.symm hrs) hst hrt hs hr ht h hy z hz b
        (by rw [hX]; exact (map_sub i r s).symm) σ
    have hc : ((quadraticCharacterMap (S:=Ks) c) σ).toAdd = weilRootBit wt v :=
      squareClass_Weil E t r s wt (Ne.symm hrt) (Ne.symm hst) hrs ht hr hs h hy z hz c
        (by rw [hX]; exact (map_sub i r t).symm) σ
    have roots : geometricRoot ws + geometricRoot wt = geometricRoot hw :=
      Subtype.ext (root_sum (model_geometric hw) ((algebraMap K Ks).injective.ne hst) hr hs ht)
    rw [aeq]
    have mul : ((quadraticCharacterMap (S:=Ks) (b*c)) σ).toAdd =
        ((quadraticCharacterMap (S:=Ks) b) σ).toAdd + ((quadraticCharacterMap (S:=Ks) c) σ).toAdd :=
      congrArg (fun f : QuadraticCharacter K Ks => (f σ).toAdd)
        ((quadraticCharacterMap (S:=Ks)).map_mul b c)
    rw [mul,hb,hc]
    exact ((weilTwo (GeometricTwo E) v).map_add _ _).symm.trans (congrArg (weilTwo (GeometricTwo E) v) roots)
  · apply squareClass_Weil E r s t hw hrs hrt hst hr hs ht h hy z hz a _ σ
    rw [hX,ha,if_neg eq,map_sub]

end
end Fpt.MilneTate.SplitKummer
