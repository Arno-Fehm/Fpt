import Fpt.References.MilneTate.CupSplitKummerPoints
import Fpt.References.MilneTate.CupElliptic
import Fpt.References.MilneTate.WeilTwoSigns

/-! The sign character of the square class x(P)−r is the two-Weil
pairing of the Kummer cocycle of P with the point (r,0). The hypotheses
give the half Q by coordinates and a representative of its Kummer class. -/

namespace Fpt.MilneTate.SplitKummer
open WeierstrassCurve WeierstrassCurve.Affine Fpt.Kummer Fpt.MilneLocalEuler Fpt.EllipticGalois
noncomputable section
attribute [local instance] Classical.decEq

variable {K : Type} [Field K] [CharP K 3]
local notation "Ks" => SeparableClosure K
local notation "G" => Gal(Ks/K)
local notation "i" => algebraMap K Ks
private local instance two_ne_zero : NeZero (2:Ks) :=
  ⟨fun h => by have := (CharP.cast_eq_zero_iff Ks 3 2).mp h; omega⟩

theorem rootValue_galois (E : WeierstrassCurve K) (r s t : K) (Q : Points E Ks) (σ : G) :
    σ (rootValue (E.map i) (i r) (i s) (i t) Q) =
      rootValue (E.map i) (i r) (i s) (i t) (σ • Q) := by
  cases Q with
  | zero => exact map_zero σ
  | some x y h =>
    change σ (halfRoot (i r) (i s) (i t) x y) = halfRoot (i r) (i s) (i t) (σ x) (σ y)
    calc
      _ = halfRoot (σ (i r)) (σ (i s)) (σ (i t)) (σ x) (σ y) :=
        halfRoot_map σ.toRingHom _ _ _ _ _
      _ = _ := by rw [σ.commutes,σ.commutes,σ.commutes]

private theorem compare_sign (a : Kˣ) (u : Ks) (hu : u^2=i (a:K)) (σ : G) (s : ZMod 2)
    (hs : σ u = (signUnit Ks (Multiplicative.ofAdd s) : Ks)*u) :
    ((quadraticCharacterMap (S:=Ks) a) σ).toAdd = s := by
  have hn : u ≠ 0 := fun h => a.ne_zero ((algebraMap K Ks).injective (by simpa [h] using hu.symm))
  have eq := mul_right_cancel₀ hn ((quadraticCharacterMap_on_root a u hu σ).symm.trans hs)
  have he : quadraticCharacterMap (S:=Ks) a σ = Multiplicative.ofAdd s :=
    (signToRoots_bijective Ks).injective (Subtype.ext (Units.ext eq))
  exact congrArg Multiplicative.toAdd he

theorem squareClass_Weil (E : WeierstrassCurve K) [E.IsElliptic] (r s t : K)
    (hw : E=model r s t) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hr : (E.map i).toAffine.Nonsingular (i r) 0) (hs : (E.map i).toAffine.Nonsingular (i s) 0)
    (ht : (E.map i).toAffine.Nonsingular (i t) 0)
    {x y : Ks} (h : (E.map i).toAffine.Nonsingular x y) (hy : y ≠ 0)
    (z : torsionTwo (cocycles G (Points E Ks))) (hz : z.val=geometricCoboundary E (.some x y h))
    (a : Kˣ) (ha : xValue (E.map i) (2 • .some x y h) - i r = i (a:K)) (σ : G) :
    letI : IsAddKleinFour (GeometricTwo E) := geometricKlein E
    ((quadraticCharacterMap (S:=Ks) a) σ).toAdd = weilTwo (GeometricTwo E)
      ((torsionCocyclesEquiv G (Points E Ks) z).val σ)
      (rootTorsion ((congrArg (fun W : WeierstrassCurve K => W.map i) hw).trans (model_map i r s t)) hr) := by
  classical
  let : IsAddKleinFour (GeometricTwo E) := geometricKlein E
  let W := E.map i
  have eqW : W = model (i r) (i s) (i t) :=
    (congrArg (fun W : WeierstrassCurve K => W.map i) hw).trans (model_map i r s t)
  let Q : Points E Ks := .some x y h
  let v : GeometricTwo E := (torsionCocyclesEquiv G (Points E Ks) z).val σ
  let T : GeometricTwo E := rootTorsion eqW hr
  have hv : v.val = σ • Q - Q := congrArg (fun c : cocycles G (Points E Ks) => c.val σ) hz
  have act : σ • Q = Q + v.val := by rw [hv]; abel
  let u := halfRoot (i r) (i s) (i t) x y
  have hu : u^2=i (a:K) := (rootValue_double_sq eqW h hy).trans ha
  have action := (rootValue_galois E r s t Q σ).trans (congrArg (rootValue W (i r) (i s) (i t)) act)
  have inj := (algebraMap K Ks).injective
  have shift := rootValue_translate eqW (inj.ne hrs) (inj.ne hrt) (inj.ne hst)
    hr hs ht h hy (show torsionTwo W.toAffine.Point from v)
  change ((quadraticCharacterMap (S:=Ks) a) σ).toAdd = (weilTwo (GeometricTwo E) v T : ZMod 2)
  apply compare_sign a u hu σ
  rw [weilTwo_apply]
  have tz : T ≠ 0 := fun hT => Point.some_ne_zero hr (congrArg Subtype.val hT)
  have ev : v=T ↔ v.val=Point.some (i r) 0 hr := Subtype.ext_iff
  have zero : v=0 ↔ v.val=0 := Subtype.ext_iff
  have iff' : (v=0 ∨ T=0 ∨ v=T) ↔ v.val=0 ∨ v.val=Point.some (i r) 0 hr := by
    rw [zero,ev]; simp only [tz,false_or]
  split at shift
  · rename_i pos
    rw [if_pos (iff'.mpr pos)]
    change σ u = (signUnit Ks (1:SignGroup) : Ks)*u
    rw [map_one,Units.val_one,one_mul]
    exact action.trans shift
  · rename_i neg
    rw [if_neg (iff'.not.mpr neg)]
    have sg : (signUnit Ks (Multiplicative.ofAdd (1:ZMod 2)) : Ks) = -1 := by
      simp [signUnit,show Multiplicative.ofAdd (1:ZMod 2) ≠ 1 by decide]
    rw [sg,neg_one_mul]
    exact action.trans shift

end
end Fpt.MilneTate.SplitKummer
