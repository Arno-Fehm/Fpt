import Fpt.Section03.CharThree.TwistLocalisation

/-! At a place where the ratio of two twists is a square, the identified
local Kummer images agree. Here the whole elliptic curve isomorphism is
defined over the ground field, so it preserves the elliptic coboundaries. -/
namespace Fpt.CharThree
noncomputable section
open Fpt.Kummer Fpt.EllipticGalois WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine
attribute [local instance] Classical.decEq

theorem geometricTwistEquiv_fixed_scale {F L : Type} [Field F] [Field L] [Algebra F L] [CharP L 3] [DecidableEq L]
    {a t s : F} {u : L} (ha : a≠0) (ht : t≠0) (hu : u≠0)
    (h : algebraMap F L s=u^2*algebraMap F L t)
    (g : Gal(L/F)) (hg : g u=u) (P : Geometric a t L) :
    geometricTwistEquiv ha ht hu h (g • P) = g • geometricTwistEquiv ha ht hu h P := by
  let e := geometricTwistEquiv ha ht hu h
  cases P with
  | zero =>
    change e (g • (0:Geometric a t L))=g • e (0:Geometric a t L)
    rw [smul_zero,map_zero,smul_zero]
  | some x y hp =>
    have hmap := (((shortModel (t^2*a) (t^3*a)).toAffine).baseChange_nonsingular g.toAlgHom.injective ..).mpr hp
    obtain ⟨h₁,e₁⟩ := geometricTwistEquiv_some ha ht hu h hp
    obtain ⟨_,e₂⟩ := geometricTwistEquiv_some ha ht hu h hmap
    change e (Point.map g.toAlgHom (.some x y hp))=Point.map g.toAlgHom (e (.some x y hp))
    rw [show e (.some x y hp)=_ from e₁,Point.map_some,Point.map_some,show e (.some _ _ hmap)=_ from e₂]
    simp only [AlgEquiv.coe_toAlgHom,map_mul,map_pow,hg]
    rfl

/-- A square twist ratio over the coefficient field preserves precisely the
classes arising from rational points in the Kummer sequence. -/
theorem absoluteTwistHOneTwo_square_forget_iff {F : Type} [Field F] [CharP F 3] {a t s : F}
    (ha : a≠0) (ht : t≠0) (hs : s≠0) (sq : IsSquare (s/t))
    (x : HOneTwo (geometricCoboundary (shortModel (t^2*a) (t^3*a)))) :
    forget (geometricCoboundary (shortModel (s^2*a) (s^3*a))) (absoluteTwistHOneTwo ha ht hs x)=0 ↔
      forget (geometricCoboundary (shortModel (t^2*a) (t^3*a))) x=0 := by
  obtain ⟨u,hu⟩ := sq
  have he : s=u^2*t := (div_eq_iff ht).mp (by simpa only [pow_two] using hu)
  have hnu : u≠0 := fun e => hs (by simp [he,e])
  let S := SeparableClosure F
  have he' : algebraMap F S s=(algebraMap F S u)^2*algebraMap F S t := by rw [he,map_mul,map_pow]
  rw [absoluteTwistHOneTwo_eq ha ht hs ((_root_.map_ne_zero _).2 hnu) he']
  exact transportHOneTwo_forget_zero_iff _ _ (fun g => geometricTwistEquiv_fixed_scale ha ht _ he' g (g.commutes u)) x

theorem modelEqHOneTwo_forget_iff {L : Type} [Field L] {W W' : WeierstrassCurve L} (h : W=W')
    (x : HOneTwo (geometricCoboundary W)) :
    forget (geometricCoboundary W') (modelEqHOneTwo h x)=0 ↔ forget (geometricCoboundary W) x=0 :=
  transportHOneTwo_forget_zero_iff _ _ (sameCurve_smul h) x

/-- The native local Kummer condition agrees on the two mapped models
whenever the ratio of the twisting scalars is a square locally. -/
theorem mappedTwistHOneTwo_square_forget_iff {F L : Type} [Field F] [Field L] [CharP L 3] (j : F →+* L)
    {a t s : F} (ha : a≠0) (ht : t≠0) (hs : s≠0) (sq : IsSquare (j s/j t))
    (x : HOneTwo (geometricCoboundary ((shortModel (t^2*a) (t^3*a)).map j))) :
    forget (geometricCoboundary ((shortModel (s^2*a) (s^3*a)).map j)) (mappedTwistHOneTwo j ha ht hs x)=0 ↔
      forget (geometricCoboundary ((shortModel (t^2*a) (t^3*a)).map j)) x=0 := by
  let et := modelEqHOneTwo (shortTwist_map j a t)
  let es := modelEqHOneTwo (shortTwist_map j a s)
  let e := absoluteTwistHOneTwo ((_root_.map_ne_zero j).2 ha) ((_root_.map_ne_zero j).2 ht)
    ((_root_.map_ne_zero j).2 hs)
  let x' := e (et x)
  change forget (geometricCoboundary ((shortModel (s^2*a) (s^3*a)).map j)) (es.symm x')=0 ↔
    forget (geometricCoboundary ((shortModel (t^2*a) (t^3*a)).map j)) x=0
  have h := modelEqHOneTwo_forget_iff (shortTwist_map j a s) (es.symm x')
  change forget (geometricCoboundary (shortModel ((j s)^2*j a) ((j s)^3*j a))) (es (es.symm x'))=0 ↔ _ at h
  rw [es.apply_symm_apply] at h
  exact h.symm.trans ((absoluteTwistHOneTwo_square_forget_iff _ _ _ sq (et x)).trans
    (modelEqHOneTwo_forget_iff (shortTwist_map j a t) x))

/-- Equality of the actual local Kummer images inside H¹(E[2]). -/
theorem mappedTwistHOneTwo_square_delta_range {F L : Type} [Field F] [Field L] [CharP L 3] (j : F →+* L)
    {a t s : F} (ha : a≠0) (ht : t≠0) (hs : s≠0) (sq : IsSquare (j s/j t))
    (dt : Function.Surjective (nsmulAddMonoidHom (α:=Points ((shortModel (t^2*a) (t^3*a)).map j) (SeparableClosure L)) 2))
    (ds : Function.Surjective (nsmulAddMonoidHom (α:=Points ((shortModel (s^2*a) (s^3*a)).map j) (SeparableClosure L)) 2)) :
    ((delta _ dt).range).map (mappedTwistHOneTwo j ha ht hs).toAddMonoidHom=(delta _ ds).range := by
  rw [delta_range,delta_range]
  let e := mappedTwistHOneTwo j ha ht hs
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (mappedTwistHOneTwo_square_forget_iff j ha ht hs sq x).mpr hx
  · intro hy
    refine ⟨e.symm y,(mappedTwistHOneTwo_square_forget_iff j ha ht hs sq (e.symm y)).mp ?_,e.apply_symm_apply y⟩
    change forget (geometricCoboundary ((shortModel (s^2*a) (s^3*a)).map j)) (e (e.symm y))=0
    rw [e.apply_symm_apply]
    exact hy

end
end Fpt.CharThree
