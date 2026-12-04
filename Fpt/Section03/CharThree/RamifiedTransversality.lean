import Fpt.Section03.CharThree.DescentNormComparison

/-! At the newly selected ramified prime the Kummer images of the old and
new elliptic curves are transverse in the actual local two-torsion cohomology. -/
namespace Fpt.CharThree
noncomputable section
open Fpt.Kummer Fpt.EllipticGalois Fpt.CompletedPlace Fpt.RamifiedQuadratic
attribute [local instance] Classical.decEq
variable {k : Type} [Field k] [CharP k 3]

private local instance placeChar (P : Place k) : CharP (FieldAt P) 3 :=
  ((inclusion P).charP_iff_charP 3).mp inferInstance

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem mapped_intersection_zero {F L : Type} [Field F] [Field L] [CharP L 3] (j : F →+* L)
    {a t s : F} (ha : a≠0) (ht : t≠0) (hs : s≠0)
    (localZero : ∀ z : HOneTwo (geometricCoboundary (shortModel ((j t)^2*j a) ((j t)^3*j a))),
      forget (geometricCoboundary (shortModel ((j t)^2*j a) ((j t)^3*j a))) z=0 →
      forget (geometricCoboundary (shortModel ((j s)^2*j a) ((j s)^3*j a)))
        (absoluteTwistHOneTwo ((_root_.map_ne_zero j).2 ha) ((_root_.map_ne_zero j).2 ht)
          ((_root_.map_ne_zero j).2 hs) z)=0 → z=0)
    (x : HOneTwo (geometricCoboundary ((shortModel (t^2*a) (t^3*a)).map j)))
    (h₁ : forget (geometricCoboundary ((shortModel (t^2*a) (t^3*a)).map j)) x=0)
    (h₂ : forget (geometricCoboundary ((shortModel (s^2*a) (s^3*a)).map j))
      (mappedTwistHOneTwo j ha ht hs x)=0) : x=0 := by
  let et := modelEqHOneTwo (shortTwist_map j a t)
  let es := modelEqHOneTwo (shortTwist_map j a s)
  let e := absoluteTwistHOneTwo ((_root_.map_ne_zero j).2 ha) ((_root_.map_ne_zero j).2 ht)
    ((_root_.map_ne_zero j).2 hs)
  have f₁ := (modelEqHOneTwo_forget_iff (shortTwist_map j a t) x).mpr h₁
  have f₂ := (modelEqHOneTwo_forget_iff (shortTwist_map j a s) (mappedTwistHOneTwo j ha ht hs x)).mpr h₂
  change forget (geometricCoboundary (shortModel ((j s)^2*j a) ((j s)^3*j a)))
    (es (es.symm (e (et x))))=0 at f₂
  rw [es.apply_symm_apply] at f₂
  exact et.injective ((localZero (et x) f₁ f₂).trans (map_zero et).symm)

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem local_intersection_zero (P : Place k) {a t s : FieldAt P}
    (ha : a≠0) (ht : t≠0) (hs : s≠0) (ram : Valued.v (s/t)=WithZero.exp (-1:ℤ))
    (hA : Valued.v a=1) (hT : Valued.v t=1) :
    ∀ x : HOneTwo (geometricCoboundary (shortModel (t^2*a) (t^3*a))),
      forget (geometricCoboundary (shortModel (t^2*a) (t^3*a))) x=0 →
      forget (geometricCoboundary (shortModel (s^2*a) (s^3*a))) (absoluteTwistHOneTwo ha ht hs x)=0 → x=0 := by
  let K := FieldAt P
  let W := shortModel (t^2*a) (t^3*a)
  let := fieldFact (Valued.v : Valuation K Γ) ram
  let : W.HasGoodReduction (integers K) := unit_twist_goodReduction P hA hT
  have hlin : Valued.v (t^2*a)=1 := by rw [map_mul,map_pow,hA,hT,one_pow,one_mul]
  have hconst : Valued.v (t^3*a)≤1 := by rw [map_mul,map_pow,hA,hT,one_pow,one_mul]
  exact kummer_intersection_zero_over_quadratic ha ht hs (fun Y hy =>
    (ramified_norm_iff_double P ram (t^2*a) (t^3*a) hlin hconst Y).mp hy)

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1700000 in
/-- When the old short curve and its old twist are units, a factor of
valuation one gives the transverse local condition in the native one-prime
Selmer comparison. -/
theorem mappedKummer_ramified_of_units (P : Place k) {a t s : RatFunc k} (ha : a≠0) (ht : t≠0) (hs : s≠0)
    (ram : P.val (s/t)=WithZero.exp (-1:ℤ)) (aunit : P.val a=1) (tunit : P.val t=1)
    (x : HOneTwo (geometricCoboundary ((shortModel (t^2*a) (t^3*a)).map (inclusion P))))
    (old : forget (geometricCoboundary ((shortModel (t^2*a) (t^3*a)).map (inclusion P))) x=0)
    (new : forget (geometricCoboundary ((shortModel (s^2*a) (s^3*a)).map (inclusion P)))
      (mappedTwistHOneTwo (inclusion P) ha ht hs x)=0) : x=0 := by
  let j := inclusion P
  have hd : Valued.v (j s/j t)=WithZero.exp (-1:ℤ) := by
    rw [←map_div₀ j s t,value_inclusion]
    exact ram
  exact mapped_intersection_zero j ha ht hs
    (local_intersection_zero P ((_root_.map_ne_zero j).2 ha) ((_root_.map_ne_zero j).2 ht)
      ((_root_.map_ne_zero j).2 hs) hd ((value_inclusion P a).trans aunit) ((value_inclusion P t).trans tunit))
    x old new

end
end Fpt.CharThree
