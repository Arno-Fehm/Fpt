import Fpt.References.MilneConstant.LocalPlaces
import Fpt.References.MilneConstant.LocalRestriction
import Fpt.References.PoonenStoll.OriginLocalisation

/-! A class that is locally trivial for the manuscript's places is
trivial at the place completions used by function-field Brauer–Hasse. -/

namespace Fpt.MilneCasselsTate.Theta
open Fpt.Kummer Fpt.EllipticGalois Fpt.MilneConstant Fpt.CharThree Fpt.CompletedPlace
noncomputable section
attribute [local instance] Classical.decEq

private def retarget {K D : Type} [Field K] [Field D] {W : WeierstrassCurve K}
    {V V' : WeierstrassCurve D} (h : V=V') (f : LocalMap W V) : LocalMap W V' := h ▸ f

private theorem retarget_lift {K D : Type} [Field K] [Field D] {W : WeierstrassCurve K}
    {V V' : WeierstrassCurve D} (h : V=V') (f : LocalMap W V) : (retarget h f).lift = f.lift := by
  subst V'; rfl

private theorem retarget_zero {K D : Type} [Field K] [Field D] {W : WeierstrassCurve K}
    {V V' : WeierstrassCurve D} (h : V=V') (f : LocalMap W V) (x : HOne (geometricCoboundary W)) :
    (retarget h f).cochains.hOne x = 0 ↔ f.cochains.hOne x = 0 := by subst V'; rfl

theorem fieldLocalisation_zero_of_composite {K B D : Type} [Field K] [Field B] [Field D]
    (W : WeierstrassCurve K) (i : K →+* B) (j : B →+* D) (u : K →+* D)
    (hu : ∀ t, j (i t)=u t) (x : HOne (geometricCoboundary W)) (hx : (fieldLocalisation W i).hOne x=0) :
    (fieldLocalisation W u).hOne x=0 := by
  let f := canonicalLocalMap W i
  let g := canonicalLocalMap (W.map i) j
  let h := canonicalLocalMap W u
  have model : (W.map i).map j = W.map u := (WeierstrassCurve.map_map ..).trans (congrArg W.map (RingHom.ext hu))
  have eq := h.hOne_eq (retarget model (f.comp g)) (fun t => by
    rw [retarget_lift]
    change (canonicalLocalMap W u).lift (algebraMap K (SeparableClosure K) t) =
      g.lift (f.lift (algebraMap K (SeparableClosure K) t))
    rw [canonicalLocalMap_base]
    exact ((congrArg g.lift (canonicalLocalMap_base W i t)).trans
      ((canonicalLocalMap_base (W.map i) j (i t)).trans (congrArg (algebraMap D (SeparableClosure D)) (hu t)))).symm)
  rw [← canonicalLocalMap_hOne W u]
  change h.cochains.hOne x = 0
  rw [eq]
  apply (retarget_zero model _ x).mpr
  rw [LocalMap.comp_hOne]
  have hfx : f.cochains.hOne x = 0 := by rw [show f.cochains.hOne=(fieldLocalisation W i).hOne from canonicalLocalMap_hOne ..]; exact hx
  rw [hfx,map_zero]

theorem sha_local_curvePlace {k : Type} [Field k] {a b : RatFunc k} (x : shaGroup a b)
    (v : AlgebraicCurve.Place k (RatFunc k)) :
    (fieldLocalisation (shortModel a b) (algebraMap (RatFunc k) v.adicCompletion)).hOne x.val=0 := by
  let p := basePlace v
  exact fieldLocalisation_zero_of_composite (shortModel a b) (inclusion p) (completionExtension v)
      (algebraMap (RatFunc k) v.adicCompletion) (fun t => completionExtension_inclusion v t) x.val
      (AddSubgroup.mem_iInf.mp x.property p)

end
end Fpt.MilneCasselsTate.Theta
