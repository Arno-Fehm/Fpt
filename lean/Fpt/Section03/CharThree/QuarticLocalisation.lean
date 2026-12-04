import Fpt.Section03.CharThree.QuarticCocycle
import Fpt.Section03.General.EllipticLocalisation

/-! Extending both coordinates of a branch root commutes with the actual
restriction on continuous Galois cohomology. Local affine solubility
therefore gives the local Kummer condition for the global covering class. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine
open Fpt.EllipticGalois Fpt.Kummer

def sameCurve {F L : Type} [Field F] [Field L] [Algebra F L] [DecidableEq L]
    {W V : WeierstrassCurve F} (h : W=V) : Points W L ≃+ Points V L :=
  h ▸ AddEquiv.refl _

theorem sameCurve_some {F L : Type} [Field F] [Field L] [Algebra F L] [DecidableEq L]
    {W V : WeierstrassCurve F} (h : W=V) {x y : L} (hs : (W.toAffine⁄L).Nonsingular x y) :
    sameCurve h (Point.some x y hs)=Point.some x y (h ▸ hs) := by cases h; rfl

theorem sameCurve_smul {F L : Type} [Field F] [Field L] [Algebra F L] [DecidableEq L]
    {W V : WeierstrassCurve F} (h : W=V) (σ : Gal(L/F)) (P : Points W L) :
    sameCurve h (σ • P)=σ • sameCurve h P := by cases h; rfl

variable {K L S T : Type} [Field K] [Field L] [Field S] [Field T]
  [Algebra K L] [Algebra K S] [Algebra K T] [Algebra L T] [Algebra S T]
  [IsScalarTower K S T] [IsScalarTower K L T]

private theorem tower_map (k : K) :
    algebraMap S T (algebraMap K S k)=algebraMap L T (algebraMap K L k) :=
  (IsScalarTower.algebraMap_apply K S T k).symm.trans (IsScalarTower.algebraMap_apply K L T k)

private theorem twist_map (a t : K) :
    (shortModel (t^2*a) (t^3*a)).baseChange L =
      shortModel ((algebraMap K L t)^2*algebraMap K L a) ((algebraMap K L t)^3*algebraMap K L a) := by
  change (shortModel _ _).map (algebraMap K L)=_
  rw [shortModel_map]
  simp

private def extendBranch {a : K} (r : BranchRoots (algebraMap K S a)) :
    BranchRoots (algebraMap L T (algebraMap K L a)) := by
  refine ⟨algebraMap S T r.val,?_⟩
  have h : r.val^4+r.val^3+algebraMap K S a=0 := by simpa [reciprocalPolynomial,IsRoot.def] using r.property
  simpa only [reciprocalPolynomial,IsRoot.def,eval_add,eval_pow,eval_X,eval_C,map_zero,map_add,map_pow,tower_map (L:=L)] using
    congrArg (algebraMap S T) h

private theorem extendSquare {t : K} {τ : S} (hτ : τ^2=algebraMap K S t) :
    (algebraMap S T τ)^2=algebraMap L T (algebraMap K L t) := by
  rw [←map_pow,hτ,tower_map (L:=L) (S:=S) t]

variable [CharP K 3] [CharP L 3] [CharP S 3] [CharP T 3] [DecidableEq S] [DecidableEq T]

omit [CharP K 3] [CharP L 3] in
private theorem chart_extends {a t : K} (ha : a≠0) (ht : t≠0) {τ : S}
    (hτ : τ^2=algebraMap K S t) (r : BranchRoots (algebraMap K S a)) :
    sameCurve (twist_map (L:=L) a t) (extendPoints (shortModel (t^2*a) (t^3*a)) L S T (geometricBranch ha ht hτ r))=
      geometricBranch ((_root_.map_ne_zero _).2 ha) ((_root_.map_ne_zero _).2 ht) (extendSquare (L:=L) (T:=T) hτ)
        (extendBranch (L:=L) (T:=T) r) := by
  obtain ⟨hn,he⟩ := geometricChart_coords ha ht hτ (branch_onQuartic _ _ r)
  obtain ⟨hn',he'⟩ := extendPoints_some (shortModel (t^2*a) (t^3*a)) L S T hn
  have haL := (_root_.map_ne_zero (algebraMap K L)).2 ha
  have htL := (_root_.map_ne_zero (algebraMap K L)).2 ht
  obtain ⟨hn'',he''⟩ := geometricChart_coords haL htL (extendSquare (L:=L) (T:=T) hτ)
    (branch_onQuartic _ _ (extendBranch (L:=L) (T:=T) r))
  change geometricBranch ha ht hτ r=_ at he
  change geometricBranch haL htL _ _ = _ at he''
  rw [he,he',sameCurve_some,he'']
  simp only [coverX,coverY,extendBranch,map_sub,map_add,map_mul,map_pow,map_one,map_zero,tower_map (L:=L)]
  rfl

variable [Normal K S] [Algebra.IsAlgebraic L T] [Algebra.IsIntegral K S]

omit [CharP K 3] in
/-- If the quartic has an affine point over L, the restriction of its
global class has zero image in H¹(L,E), using the global and local
separable extensions related by the chosen embedding. -/
theorem localCochain_branch_forget_of_point {a t : K} (ha : a≠0) (ht : t≠0) {τ : S}
    (hτ : τ^2=algebraMap K S t) (r : BranchRoots (algebraMap K S a)) {x y : L}
    (hy : y^2=algebraMap K L t*(algebraMap K L a*x^4+x+1)) :
    (localCochainMap (shortModel (t^2*a) (t^3*a)) L S T).hOne
      (forget (coboundary Gal(S/K) (Geometric a t S)) (branchClass ha ht hτ r))=0 := by
  let W := shortModel (t^2*a) (t^3*a)
  let a' := algebraMap K L a
  let t' := algebraMap K L t
  let ha' : a'≠0 := (_root_.map_ne_zero _).2 ha
  let ht' : t'≠0 := (_root_.map_ne_zero _).2 ht
  let τ' := algebraMap S T τ
  have hτ' : τ'^2=algebraMap L T t' := extendSquare hτ
  let r' := extendBranch (L:=L) (T:=T) r
  let e : Points (W.baseChange L) T ≃+ Geometric a' t' T := sameCurve (twist_map a t)
  have hl := branchClass_forget_eq_zero_of_original ha' ht' hτ' r' hy
  change QuotientAddGroup.mk' _ (branchCocycle ha' ht' hτ' r').val=0 at hl
  obtain ⟨B,hB⟩ := (QuotientAddGroup.eq_zero_iff _).mp hl
  change QuotientAddGroup.mk' _ ((localCochainMap W L S T).cocycles (branchCocycle ha ht hτ r).val)=0
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨e.symm B,?_⟩
  apply Subtype.ext
  funext σ
  let φ := restrictGalois K L S T σ
  change σ • e.symm B-e.symm B=extendPoints W L S T
    (geometricBranch ha ht hτ (conjBranch φ r)-geometricBranch ha ht hτ r)
  apply e.injective
  rw [map_sub,map_sub,map_sub]
  have he : e (σ • e.symm B)=σ • B := (sameCurve_smul (twist_map a t) σ (e.symm B)).trans (by rw [e.apply_symm_apply])
  rw [he,e.apply_symm_apply]
  have hr : extendBranch (L:=L) (T:=T) (conjBranch φ r)=conjBranch σ r' :=
    Subtype.ext (restrictGalois_apply K L S T σ r.val)
  change σ • B-B=sameCurve (twist_map (L:=L) a t) (extendPoints W L S T _)-
    sameCurve (twist_map (L:=L) a t) (extendPoints W L S T _)
  rw [chart_extends ha ht hτ (conjBranch φ r),chart_extends ha ht hτ r,hr]
  exact congrFun (congrArg Subtype.val hB) σ

end

noncomputable section
attribute [local instance] Classical.decEq
open Fpt.EllipticGalois Fpt.Kummer

/-- For any field embedding, the localisation used in the manuscript
kills the elliptic obstruction when the quartic has a local affine point. -/
theorem fieldLocalisation_branch_forget_of_point {F E : Type} [Field F] [Field E] [CharP F 3] [CharP E 3]
    (ι : F →+* E) {a t : F} (ha : a≠0) (ht : t≠0) {τ : SeparableClosure F}
    (hτ : τ^2=algebraMap F (SeparableClosure F) t) (r : BranchRoots (algebraMap F (SeparableClosure F) a))
    {x y : E} (hy : y^2=ι t*(ι a*x^4+x+1)) :
    (fieldLocalisation (shortModel (t^2*a) (t^3*a)) ι).hOne
      (forget (geometricCoboundary (shortModel (t^2*a) (t^3*a))) (branchClass ha ht hτ r))=0 := by
  let := ι.toAlgebra
  let : Algebra F (SeparableClosure E) := ((algebraMap E (SeparableClosure E)).comp ι).toAlgebra
  let : IsScalarTower F E (SeparableClosure E) := IsScalarTower.of_algebraMap_eq' rfl
  let j : SeparableClosure F →ₐ[F] SeparableClosure E := IsSepClosed.lift
  let := j.toAlgebra
  exact localCochain_branch_forget_of_point (K:=F) (L:=E) (S:=SeparableClosure F) (T:=SeparableClosure E) ha ht hτ r hy

end
end Fpt.CharThree
