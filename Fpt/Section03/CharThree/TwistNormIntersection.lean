import Fpt.Section03.CharThree.SquareTwistKummer
import Fpt.Section03.General.Multiquadratic
import Fpt.References.MorganNormIntersection

/-! The quadratic twist action in Morgan's norm-intersection calculation
is the Galois action on the actual geometrically isomorphic short model. -/
namespace Fpt.CharThree
noncomputable section
open Fpt.Kummer Fpt.EllipticGalois Fpt.Morgan WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine
attribute [local instance] Classical.decEq

theorem geometricTwistEquiv_flipped_scale {F L : Type} [Field F] [Field L] [Algebra F L] [CharP L 3] [DecidableEq L]
    {a t s : F} {u : L} (ha : a≠0) (ht : t≠0) (hu : u≠0) (h : algebraMap F L s=u^2*algebraMap F L t)
    (g : Gal(L/F)) (hg : g u= -u) (P : Geometric a t L) :
    geometricTwistEquiv ha ht hu h (g • P) = -(g • geometricTwistEquiv ha ht hu h P) := by
  let e := geometricTwistEquiv ha ht hu h
  cases P with
  | zero =>
    change e (g • (0:Geometric a t L))= -(g • e (0:Geometric a t L))
    rw [smul_zero,map_zero,smul_zero,neg_zero]
  | some x y hp =>
    have hmap := (((shortModel (t^2*a) (t^3*a)).toAffine).baseChange_nonsingular g.toAlgHom.injective ..).mpr hp
    obtain ⟨_,e₁⟩ := geometricTwistEquiv_some ha ht hu h hp
    obtain ⟨_,e₂⟩ := geometricTwistEquiv_some ha ht hu h hmap
    change e (Point.map g.toAlgHom (.some x y hp))= -Point.map g.toAlgHom (e (.some x y hp))
    rw [show e (.some x y hp)=_ from e₁,Point.map_some,Point.map_some,show e (.some _ _ hmap)=_ from e₂,Point.neg_some]
    simp only [AlgEquiv.coe_toAlgHom,map_mul,map_pow,hg,neg_sq]
    have hy : ((shortModel (s^2*a) (s^3*a)).toAffine⁄L).negY (u^2*g x) ((-u)^3*g y)=u^3*g y := by
      simp [shortModel,WeierstrassCurve.Affine.negY,WeierstrassCurve.baseChange]
      ring
    simp only [hy]
    rfl

variable {F : Type} [Field F] [CharP F 3] {a t s : F}
local notation "S" => SeparableClosure F
local notation "G" => Gal(SeparableClosure F/F)

omit [CharP F 3] in
private theorem scale_squared {u : S} (ht : t≠0) (h : algebraMap F S s=u^2*algebraMap F S t) :
    u^2=algebraMap F S (s/t) := by
  rw [map_div₀]
  exact (eq_div_iff ((_root_.map_ne_zero _).2 ht)).mpr h.symm

omit [CharP F 3] in
/-- If the ratio is nonsquare there is a Galois conjugation flipping the
chosen square root. -/
theorem exists_flipped_scale {u : S} (ht : t≠0) (h : algebraMap F S s=u^2*algebraMap F S t)
    (hn : ¬IsSquare (s/t)) : ∃ g : G, g u≠u := by
  by_contra! hf
  obtain ⟨q,hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed u).mpr hf
  apply hn
  refine ⟨q,(algebraMap F S).injective ?_⟩
  rw [map_mul,hq,←pow_two,scale_squared ht h]

omit [CharP F 3] in
private theorem stabilizer_index_two {u : S} (ht : t≠0) (h : algebraMap F S s=u^2*algebraMap F S t)
    {τ : G} (htau : τ u≠u) : (MulAction.stabilizer G u).index=2 := by
  have sq := scale_squared ht h
  have rot := (Fpt.Multiquadratic.root_conjugate sq τ).resolve_left htau
  have distinct : u≠ -u := fun e => htau (rot.trans e.symm)
  rw [MulAction.index_stabilizer]
  have set_eq : MulAction.orbit G u={u,-u} := by
    ext x
    rw [MulAction.mem_orbit_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨g,rfl⟩
      exact Fpt.Multiquadratic.root_conjugate sq g
    · rintro (rfl|rfl)
      · exact ⟨1,rfl⟩
      · exact ⟨τ,rot⟩
  rw [set_eq,Set.ncard_pair distinct]

set_option maxHeartbeats 1200000 in
/-- Testing the actual twisted Kummer condition gives Morgan's two
coboundary formulas on and off the subgroup fixing the square root. -/
theorem twisted_kummer_iff_boundary {u : S} (ha : a≠0) (ht : t≠0) (hs : s≠0) (hu : u≠0)
    (h : algebraMap F S s=u^2*algebraMap F S t) (z : torsionTwo (cocycles G (Geometric a t S))) :
    forget (geometricCoboundary (shortModel (s^2*a) (s^3*a)))
      (absoluteTwistHOneTwo ha ht hs (QuotientAddGroup.mk' _ z))=0 ↔
      twistedBoundary (MulAction.stabilizer G u) z.val.val := by
  let e := geometricTwistEquiv ha ht hu h
  let H := MulAction.stabilizer G u
  have fixed (g : G) (hg : g∈H) (P) : e (g • P)=g • e P := geometricTwistEquiv_fixed_scale ha ht hu h g hg P
  have flip (g : G) (hg : g∉H) (P) : e (g • P)= -(g • e P) :=
    geometricTwistEquiv_flipped_scale ha ht hu h g ((Fpt.Multiquadratic.root_conjugate (scale_squared ht h) g).resolve_left hg) P
  rw [absoluteTwistHOneTwo_eq ha ht hs hu h]
  change QuotientAddGroup.mk' (geometricCoboundary (shortModel (s^2*a) (s^3*a))).range
      (transportTwoCocycles e (geometricTwistEquiv_equivariant_on_two ha ht hs hu h) z).val=0 ↔ _
  rw [QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨e.symm B,fun g => ⟨fun hg => e.injective ?_,fun hg => e.injective ?_⟩⟩
    · rw [map_sub,fixed g hg,e.apply_symm_apply]
      exact (congrFun (congrArg Subtype.val hB) g).symm
    · rw [map_sub,map_neg,flip g hg,e.apply_symm_apply,neg_neg]
      exact (congrFun (congrArg Subtype.val hB) g).symm
  · rintro ⟨q,hq⟩
    refine ⟨e q,Subtype.ext (funext (fun g => ?_))⟩
    change g • e q-e q=e (z.val.val g)
    by_cases hg : g∈H
    · rw [(hq g).1 hg,map_sub,fixed g hg]
    · rw [(hq g).2 hg,map_sub,map_neg,flip g hg,neg_neg]

/-- The intersection of the actual Kummer conditions on the two twists
consists exactly of classes given by quadratic norms of fixed points. -/
theorem actual_twist_intersection_is_norm {u : S} (ha : a≠0) (ht : t≠0) (hs : s≠0) (hu : u≠0)
    (h : algebraMap F S s=u^2*algebraMap F S t) {τ : G} (htau : τ u≠u)
    (z : torsionTwo (cocycles G (Geometric a t S))) :
    (forget (geometricCoboundary (shortModel (t^2*a) (t^3*a))) (QuotientAddGroup.mk' _ z)=0 ∧
      forget (geometricCoboundary (shortModel (s^2*a) (s^3*a)))
        (absoluteTwistHOneTwo ha ht hs (QuotientAddGroup.mk' _ z))=0) ↔
      ∃ r p : Geometric a t S, (∀ g : MulAction.stabilizer G u, g.val • r=r) ∧
        r+τ • r=2 • p ∧ ∀ g : G, z.val.val g=g • p-p := by
  rw [twisted_kummer_iff_boundary ha ht hs hu h z]
  have hfirst : forget (geometricCoboundary (shortModel (t^2*a) (t^3*a))) (QuotientAddGroup.mk' _ z)=0 ↔
      isCoboundary z.val.val := by
    rw [forget_mk,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
    exact ⟨fun ⟨p,hp⟩ => ⟨p,fun g => (congrFun (congrArg Subtype.val hp) g).symm⟩,
      fun ⟨p,hp⟩ => ⟨p,Subtype.ext (funext (fun g => (hp g).symm))⟩⟩
  rw [hfirst]
  exact intersection_is_norm _ (stabilizer_index_two ht h htau) τ htau _ (fun g =>
    congrArg (fun c : cocycles G (Geometric a t S) => c.val g) z.property)

end
end Fpt.CharThree
