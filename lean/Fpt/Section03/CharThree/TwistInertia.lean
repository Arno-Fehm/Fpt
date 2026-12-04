import Fpt.Section03.CharThree.TwistLocalisation
import Fpt.Section03.General.TransportInertia

/-! Restriction to an inertia subgroup on the actual mapped models is
compatible with the two-torsion identification of any quadratic twist. -/
namespace Fpt.CharThree
noncomputable section
open Fpt.Kummer Fpt.EllipticGalois
attribute [local instance] Classical.decEq

private theorem modelEq_trivialOn {L : Type} [Field L] (I : Subgroup Gal(SeparableClosure L/L))
    {E E' : WeierstrassCurve L} (h : E=E') (x : HOneTwo (geometricCoboundary E)) :
    TrivialOn I (modelEqHOneTwo h x) ↔ TrivialOn I x :=
  trivialOn_transport I (sameCurve h) (fun g q _ => sameCurve_smul h g q) x

private theorem twist_trivialOn {L : Type} [Field L] [CharP L 3] (I : Subgroup Gal(SeparableClosure L/L))
    {a t s : L} (ha : a≠0) (ht : t≠0) (hs : s≠0)
    (x : HOneTwo (geometricCoboundary (shortModel (t^2*a) (t^3*a)))) :
    TrivialOn I (absoluteTwistHOneTwo ha ht hs x) ↔ TrivialOn I x := by
  let h := exists_twist_scale ht hs
  exact trivialOn_transport I _ (geometricTwistEquiv_equivariant_on_two ha ht hs h.choose_spec.1 h.choose_spec.2) x

theorem mappedTwist_trivialOn {F L : Type} [Field F] [Field L] [CharP L 3] (j : F →+* L)
    (I : Subgroup Gal(SeparableClosure L/L)) {a t s : F} (ha : a≠0) (ht : t≠0) (hs : s≠0)
    (x : HOneTwo (geometricCoboundary ((shortModel (t^2*a) (t^3*a)).map j))) :
    TrivialOn I (mappedTwistHOneTwo j ha ht hs x) ↔ TrivialOn I x := by
  let et := modelEqHOneTwo (shortTwist_map j a t)
  let es := modelEqHOneTwo (shortTwist_map j a s)
  let e := absoluteTwistHOneTwo ((_root_.map_ne_zero j).2 ha) ((_root_.map_ne_zero j).2 ht)
    ((_root_.map_ne_zero j).2 hs)
  let y := e (et x)
  have left := modelEq_trivialOn I (shortTwist_map j a s) (es.symm y)
  change TrivialOn I (es (es.symm y)) ↔ TrivialOn I (es.symm y) at left
  rw [es.apply_symm_apply] at left
  exact left.symm.trans ((twist_trivialOn I _ _ _ (et x)).trans
    (modelEq_trivialOn I (shortTwist_map j a t) x))

end
end Fpt.CharThree
