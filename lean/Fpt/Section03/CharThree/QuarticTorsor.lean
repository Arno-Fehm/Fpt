import Fpt.Section03.CharThree.QuarticCover
import Fpt.Section03.CharThree.TorsionAction
import Mathlib.Logic.Equiv.Option
import Mathlib.SetTheory.Cardinal.NatCard

/-! The four branch roots form a torsor under the actual kernel of doubling.
The action and the field of definition are obtained from the reciprocal
quartic chart. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine
open Fpt.EllipticGalois

private def rootSetEquiv {K : Type} [Field K] (f : K[X]) (h : f≠0) :
    f.rootSet K ≃ {x : K // f.IsRoot x} :=
  Equiv.subtypeEquivRight (fun x => by rw [mem_rootSet,and_iff_right h]; simp [IsRoot.def])

private theorem card_roots {K : Type} [Field K] {f : K[X]} (h : f≠0) (hs : f.Separable) (hp : f.Splits) :
    Nat.card {x : K // f.IsRoot x}=f.natDegree := by
  rw [← Nat.card_congr (rootSetEquiv f h),Nat.card_eq_fintype_card]
  exact card_rootSet_eq_natDegree hs (by simpa using hp)

private def nonzeroTorsionEquiv {K : Type} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K) :
    {x : Fpt.Kummer.torsionTwo W.Point // x≠0} ≃ NonzeroTwoTorsion W where
  toFun x := ⟨x.val.val,fun he => x.property (Subtype.ext he),
    by rw [←two_nsmul]; exact x.val.property⟩
  invFun x := ⟨⟨x.val,by change 2 • x.val=0; rw [two_nsmul,x.property.2]⟩,
    fun he => x.property.1 (congrArg Subtype.val he)⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {K : Type} [Field K] [CharP K 3] [DecidableEq K]

/-- The nonzero two-torsion is parametrized by the three roots of the
cubic. With the identity this gives four points over a splitting field. -/
theorem card_twist_torsion {a t : K} (ha : a≠0) (ht : t≠0) (hc : (cubicResolvent a).Splits) :
    Nat.card (Fpt.Kummer.torsionTwo (TwistCurve a t).Point)=4 := by
  classical
  let V := Fpt.Kummer.torsionTwo (TwistCurve a t).Point
  let e := (nonzeroTorsionEquiv (TwistCurve a t)).trans (resolventEquivTwoTorsion ha ht).symm
  have hn : Nat.card {x : V // x≠0}=3 :=
    (Nat.card_congr e).trans ((card_roots (cubicResolvent_monic a).ne_zero (cubicResolvent_separable ha) hc).trans (cubicResolvent_degree a))
  let : Finite {x : V // x≠0} := Nat.finite_of_card_ne_zero (hn ▸ (by decide : (3:ℕ)≠0))
  rw [←Nat.card_congr (Equiv.optionSubtypeNe (0:V)),Finite.card_option,hn]

/-- The difference between two branch points is genuine two-torsion. -/
def branchDifference {a t τ : K} (ha : a≠0) (ht : t≠0) (hτ : τ^2=t)
    (r s : BranchRoots a) : Fpt.Kummer.torsionTwo (TwistCurve a t).Point :=
  ⟨branchPoint ha ht hτ r-branchPoint ha ht hτ s,by
    change (2 : ℕ) • (branchPoint ha ht hτ r-branchPoint ha ht hτ s)=0
    rw [nsmul_sub,branchPoint_double,branchPoint_double,sub_self]⟩

/-- After the quartic and cubic split, subtracting a chosen branch point
identifies all four branch roots with the full two-torsion. -/
def branchTorsorEquiv {a t τ : K} (ha : a≠0) (ht : t≠0) (hτ : τ^2=t)
    (hq : (reciprocalPolynomial a).Splits) (hc : (cubicResolvent a).Splits) (r : BranchRoots a) :
    BranchRoots a ≃ Fpt.Kummer.torsionTwo (TwistCurve a t).Point := by
  let V := Fpt.Kummer.torsionTwo (TwistCurve a t).Point
  have hfour := card_twist_torsion ha ht hc
  letI : Finite V := Nat.finite_of_card_ne_zero (hfour ▸ (by decide : (4:ℕ)≠0))
  apply Equiv.ofBijective (fun s => branchDifference ha ht hτ s r)
  apply (Nat.bijective_iff_injective_and_card _).2
  refine ⟨fun x y he => branchPoint_injective ha ht hτ (sub_left_inj.mp (congrArg Subtype.val he)),?_⟩
  exact (card_roots (reciprocal_monic a).ne_zero (reciprocal_separable ha) hq).trans ((reciprocal_natDegree a).trans hfour.symm)

/-- Changing the model by an equality of Weierstrass equations preserves
the coordinates and the group law on points. -/
private def sameModel {L : Type} [Field L] [DecidableEq L] {W W' : WeierstrassCurve.Affine L}
    (h : W=W') : W.Point ≃+ W'.Point := h ▸ AddEquiv.refl _

private theorem sameModel_some {L : Type} [Field L] [DecidableEq L] {W W' : WeierstrassCurve.Affine L}
    (h : W=W') {x y : L} (hn : W.Nonsingular x y) :
    sameModel h (Point.some x y hn)=Point.some x y (h ▸ hn) := by cases h; rfl

variable {F L : Type} [Field F] [Field L] [Algebra F L] [CharP F 3] [CharP L 3] [DecidableEq L]

/-- Geometric points on the Jacobian of the quadratic twist. -/
abbrev Geometric (a t : F) (L : Type) [Field L] [Algebra F L] :=
  Points (shortModel (t^2*a) (t^3*a)) L

/-- The two presentations of the same base-changed group of points. -/
def toGeometric (a t : F) :
    (TwistCurve (algebraMap F L a) (algebraMap F L t)).Point ≃+ Geometric a t L :=
  sameModel (twist_baseChange a t).symm

omit [CharP F 3] [CharP L 3] in
theorem toGeometric_some (a t : F) {x y : L}
    (h : (TwistCurve (algebraMap F L a) (algebraMap F L t)).Nonsingular x y) :
    ∃ h' : ((shortModel (t^2*a) (t^3*a)).toAffine⁄L).Nonsingular x y,
      toGeometric a t (Point.some x y h)=Point.some x y h' :=
  ⟨_,sameModel_some _ _⟩

omit [CharP F 3] [CharP L 3] in
theorem toGeometric_symm_some (a t : F) {x y : L} (h : ((shortModel (t^2*a) (t^3*a)).toAffine⁄L).Nonsingular x y) :
    ∃ h' : (TwistCurve (algebraMap F L a) (algebraMap F L t)).Nonsingular x y,
      (toGeometric a t).symm (Point.some x y h)=Point.some x y h' := by
  let hn : (TwistCurve (algebraMap F L a) (algebraMap F L t)).Nonsingular x y := twist_baseChange (L:=L) a t ▸ h
  exact ⟨hn,(toGeometric (L:=L) a t).symm_apply_eq.mpr (toGeometric_some a t hn).choose_spec.symm⟩

/-- The quartic chart using geometric points of the base model. -/
def geometricChart {a t : F} (ha : a≠0) (ht : t≠0) {τ : L} (hτ : τ^2=algebraMap F L t)
    (z v : L) (h : OnQuartic (algebraMap F L a) (algebraMap F L t) z v) : Geometric a t L :=
  toGeometric a t (coverPoint ((_root_.map_ne_zero _).2 ha) ((_root_.map_ne_zero _).2 ht) hτ z v h)

omit [CharP F 3] in
theorem geometricChart_coords {a t : F} (ha : a≠0) (ht : t≠0) {τ z v : L}
    (hτ : τ^2=algebraMap F L t) (h : OnQuartic (algebraMap F L a) (algebraMap F L t) z v) :
    ∃ hn : ((shortModel (t^2*a) (t^3*a)).toAffine⁄L).Nonsingular (coverX (algebraMap F L t) τ z v) (coverY (algebraMap F L t) τ z v),
      geometricChart ha ht hτ z v h=(Point.some _ _ hn : Geometric a t L) :=
  ⟨_,sameModel_some _ _⟩

omit [CharP F 3] [CharP L 3] [DecidableEq L] in
theorem conj_square {t : F} {τ : L} (hτ : τ^2=algebraMap F L t) (σ : Gal(L/F)) :
    (σ τ)^2=algebraMap F L t := by rw [←map_pow,hτ,σ.commutes]

omit [CharP F 3] [CharP L 3] [DecidableEq L] in
theorem conj_quartic {a t : F} {z v : L} (h : OnQuartic (algebraMap F L a) (algebraMap F L t) z v)
    (σ : Gal(L/F)) : OnQuartic (algebraMap F L a) (algebraMap F L t) (σ z) (σ v) := by
  change (σ v)^2 = _
  simpa only [map_pow,map_mul,map_add,σ.commutes] using congrArg σ (show v^2=_ from h)

omit [CharP F 3] in
theorem geometricChart_conj {a t : F} (ha : a≠0) (ht : t≠0) {τ z v : L}
    (hτ : τ^2=algebraMap F L t) (h : OnQuartic (algebraMap F L a) (algebraMap F L t) z v) (σ : Gal(L/F)) :
    σ • geometricChart ha ht hτ z v h=geometricChart ha ht (conj_square hτ σ) (σ z) (σ v) (conj_quartic h σ) := by
  obtain ⟨hn,he⟩ := geometricChart_coords ha ht hτ h
  obtain ⟨hn',he'⟩ := geometricChart_coords ha ht (conj_square hτ σ) (conj_quartic h σ)
  rw [he,he']
  change Point.some (σ (coverX (algebraMap F L t) τ z v)) (σ (coverY (algebraMap F L t) τ z v)) _=Point.some _ _ _
  simp only [coverX,coverY,map_sub,map_pow,map_mul,map_add,map_one,σ.commutes t]

omit [CharP F 3] in
/-- Differences of chart points are independent of the square root
and transform equivariantly under the absolute Galois group. -/
theorem geometricChart_difference_conj {a t : F} (ha : a≠0) (ht : t≠0) {τ z₁ v₁ z₂ v₂ : L}
    (hτ : τ^2=algebraMap F L t) (h₁ : OnQuartic (algebraMap F L a) (algebraMap F L t) z₁ v₁)
    (h₂ : OnQuartic (algebraMap F L a) (algebraMap F L t) z₂ v₂) (σ : Gal(L/F)) :
    σ • (geometricChart ha ht hτ z₁ v₁ h₁-geometricChart ha ht hτ z₂ v₂ h₂)=
      geometricChart ha ht hτ (σ z₁) (σ v₁) (conj_quartic h₁ σ)-geometricChart ha ht hτ (σ z₂) (σ v₂) (conj_quartic h₂ σ) := by
  rw [smul_sub,geometricChart_conj ha ht hτ h₁,geometricChart_conj ha ht hτ h₂]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((conj_square hτ σ).trans hτ.symm) with he | he
  · congr 2
  · simp only [geometricChart]
    have ha' := (_root_.map_ne_zero (algebraMap F L)).2 ha
    have ht' := (_root_.map_ne_zero (algebraMap F L)).2 ht
    have hc (z v : L) (h : OnQuartic (algebraMap F L a) (algebraMap F L t) z v) :
        coverPoint ha' ht' (conj_square hτ σ) z v h=
          coverPoint ha' ht' hτ z v h - coverCenter ha' ht' hτ := by
      have hs : ( -τ)^2=algebraMap F L t := by simpa using hτ
      calc
        _ = coverPoint ha' ht' hs z v h := by congr 1
        _ = _ := coverPoint_change_root ha' ht' hτ h
    rw [hc,hc,map_sub,map_sub]
    abel

omit [CharP F 3] in
/-- The difference of two quartic points on the Jacobian is independent
of the choice of the twisting square root. -/
theorem geometricChart_difference_choice {a t : F} (ha : a≠0) (ht : t≠0) {τ η z₁ v₁ z₂ v₂ : L}
    (hτ : τ^2=algebraMap F L t) (hη : η^2=algebraMap F L t)
    (h₁ : OnQuartic (algebraMap F L a) (algebraMap F L t) z₁ v₁)
    (h₂ : OnQuartic (algebraMap F L a) (algebraMap F L t) z₂ v₂) :
    geometricChart ha ht hτ z₁ v₁ h₁-geometricChart ha ht hτ z₂ v₂ h₂ =
      geometricChart ha ht hη z₁ v₁ h₁-geometricChart ha ht hη z₂ v₂ h₂ := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hτ.trans hη.symm) with he | he
  · subst τ; rfl
  · subst τ
    simp only [geometricChart,coverPoint_change_root _ _ hη,map_sub]
    abel

end
end Fpt.CharThree
