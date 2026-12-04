import Fpt.References.MilneConstant.MixedTateEllipticPoints
import Fpt.References.MilneConstant.QuotientTateComparison
import Fpt.References.MilneConstant.SupersingularTate
import Fpt.References.MilneConstant.EllipticSchemeEndomorphism
import Mathlib.LinearAlgebra.Trace

/-! Scalar extension of the geometric Tate action of a projective endomorphism. -/

namespace Fpt.MilneConstant.ShaTate

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj AlgebraicGeometry
open Fpt.CharThree WeierstrassCurve TateGraph AddCommGroup
open scoped CategoryTheory.Obj TensorProduct

noncomputable section
set_option quotPrecheck false

attribute [local instance] Classical.decEq

variable {k K : Type} [Field k] [CharP k 3] [Field K] [CharP K 3] [Algebra k K]

local notation "φ" => algebraMap k K
local notation "β" => Spec.map (CommRingCat.ofHom (φ))
local notation "W" => constantModel k
local notation "Wₖ" => constantModel K
local notation "E" => Over.mk (W).projModelOver
local notation "Eₖ" => Over.mk (Wₖ).projModelOver
local notation "P" => (Wₖ).toAffine.Point
local notation "R" => ℤ_[2]
local notation "Q" => ℚ_[2]

local instance : (W).IsElliptic := shortModel_elliptic one_ne_zero
local instance : (Wₖ).IsElliptic := shortModel_elliptic one_ne_zero

private def modelBaseChangeIso (V : WeierstrassCurve K) (h : V = (W).map (φ)) :
    Over.mk V.projModelOver ≅ (Over.pullback (β)).obj (E) := by
  subst V
  exact (W).projModelOverBaseChangeIso (φ)

private instance modelBaseChangeIso_monoid (V : WeierstrassCurve K) [V.IsElliptic]
    (h : V = (W).map (φ)) : IsMonHom (modelBaseChangeIso V h).hom := by
  subst V
  exact isMonHom_projModelOverBaseChangeIso_hom _ _

private def modelProjection (V : WeierstrassCurve K) (h : V = (W).map (φ)) :
    (Over.map (β)).obj (Over.mk V.projModelOver) ⟶ E := by
  subst V
  exact Over.homMk ((W).projModelBaseChange (φ)) ((W).projModelBaseChange_projModelOver (φ))

omit [CharP k 3] [CharP K 3] in
private theorem modelBaseChangeIso_fst (V : WeierstrassCurve K) (h : V = (W).map (φ)) :
    (modelBaseChangeIso V h).hom.left ≫ pullback.fst (W).projModelOver (β) =
      (modelProjection V h).left := by
  subst V
  exact (W).projModelOverBaseChangeIso_hom_left_fst (φ)

/-- The canonical scalar extension isomorphism for the constant projective curve. -/
def constantProjectiveBaseChangeIso : Eₖ ≅ (Over.pullback (β)).obj (E) :=
  modelBaseChangeIso (Wₖ) (Supersingular.base_eq (φ)).symm

instance constantProjectiveBaseChangeIso_monoid :
    IsMonHom (constantProjectiveBaseChangeIso (k := k) (K := K)).hom :=
  modelBaseChangeIso_monoid (Wₖ) (Supersingular.base_eq (φ)).symm

/-- Scalar extension of the actual endomorphism, transported to the constant equation. -/
def constantProjectiveEndBaseChange (f : E ⟶ E) : Eₖ ⟶ Eₖ :=
  (constantProjectiveBaseChangeIso (k := k) (K := K)).hom ≫
    (Over.pullback (β)).map f ≫ (constantProjectiveBaseChangeIso (k := k) (K := K)).inv

instance constantProjectiveEndBaseChange_monoid (f : E ⟶ E) [IsMonHom f] :
    IsMonHom (constantProjectiveEndBaseChange (k := k) (K := K) f) := by
  unfold constantProjectiveEndBaseChange
  infer_instance

omit [CharP k 3] [CharP K 3] in
/-- The geometric endomorphism commutes with the projection to the ground curve. -/
theorem constantProjectiveEndBaseChange_projection (f : E ⟶ E) :
    (constantProjectiveEndBaseChange (k := k) (K := K) f).left ≫
        (constantProjectiveSourceMap (l := k) (K := K)).left =
      (constantProjectiveSourceMap (l := k) (K := K)).left ≫ f.left := by
  let e := constantProjectiveBaseChangeIso (k := k) (K := K)
  let p := (constantProjectiveSourceMap (l := k) (K := K)).left
  let π := pullback.fst (W).projModelOver (β)
  have he : e.hom.left ≫ π = p :=
    modelBaseChangeIso_fst (Wₖ) (Supersingular.base_eq (φ)).symm
  have hei : e.inv.left ≫ p = π := by
    rw [← he, ← Category.assoc, ← Over.comp_left, Iso.inv_hom_id]
    simp
  have hf : ((Over.pullback (β)).map f).left ≫ π = π ≫ f.left :=
    pullback.lift_fst _ _ _
  change (e.hom.left ≫ ((Over.pullback (β)).map f).left ≫ e.inv.left) ≫ p = p ≫ f.left
  rw [Category.assoc, Category.assoc, hei, hf, ← Category.assoc, he]

/-- A point map of the scalar-extended endomorphism intertwines the action
on the original geometric points via the fixed coordinate equivalence. -/
theorem constantProjectiveGeoPoints_endBaseChange (f : E ⟶ E) [IsMonHom f] (a : AddMonoid.End P)
    (acts : ∀ x : P, ((Wₖ).projModelPointsEquiv.symm x).val ≫
      (constantProjectiveEndBaseChange (k := k) (K := K) f).left =
      ((Wₖ).projModelPointsEquiv.symm (a x)).val)
    (x : P) :
    onGeometricPoints (k := k) (K := K) f (constantProjectiveGeoPoints (l := k) x) =
      constantProjectiveGeoPoints (l := k) (a x) := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change ((constantProjectiveGeoPoints (l := k) x).toMul).left ≫ f.left =
    ((constantProjectiveGeoPoints (l := k) (a x)).toMul).left
  rw [constantProjectiveGeoPoints_left, constantProjectiveGeoPoints_left, ← acts x,
    Category.assoc, Category.assoc, constantProjectiveEndBaseChange_projection (k := k) (K := K) f]

/-- Naturality of the geometric point comparison for the actual scalar-extended endomorphism. -/
theorem constantProjectiveGeoPoints_endBaseChange_apply (f : E ⟶ E) [IsMonHom f] (x : P) :
    onGeometricPoints (k := k) (K := K) f (constantProjectiveGeoPoints (l := k) x) =
      constantProjectiveGeoPoints (l := k)
        (projectiveEndOnAffine (Wₖ) (constantProjectiveEndBaseChange (k := k) (K := K) f) x) :=
  constantProjectiveGeoPoints_endBaseChange (k := k) (K := K) f _
    (projectiveEndOnAffine_section (Wₖ) (constantProjectiveEndBaseChange (k := k) (K := K) f)) x

/-- The two integral Tate actions are conjugate, so their two-adic traces agree. -/
theorem trace_constantProjectiveEnd_eq_of_pointAction (f : E ⟶ E) [IsMonHom f] (a : AddMonoid.End P)
    (acts : ∀ x : P, ((Wₖ).projModelPointsEquiv.symm x).val ≫
      (constantProjectiveEndBaseChange (k := k) (K := K) f).left =
      ((Wₖ).projModelPointsEquiv.symm (a x)).val) :
    LinearMap.trace R (T (Gp (k := k) (K := K) E))
        (tateModule.map (onGeometricPoints (k := k) (K := K) f)) =
      LinearMap.trace R (T P) (tateModule.map a) := by
  let e := tateModule.congr (ℓ := 2) (constantProjectiveGeoPoints (l := k) (K := K))
  have h : e.conj (tateModule.map a) = tateModule.map (onGeometricPoints (k := k) (K := K) f) := by
    apply LinearMap.ext
    intro t
    obtain ⟨x, rfl⟩ := e.surjective t
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, e.symm_apply_apply]
    apply Subtype.ext
    funext j
    exact (constantProjectiveGeoPoints_endBaseChange (k := k) (K := K) f a acts (x.val j)).symm
  rw [← h, LinearMap.trace_conj']

variable [IsSepClosed K]

/-- The rational Tate action has the coefficient image of the geometric integral trace. -/
theorem trace_constantProjectiveEnd_baseChange_eq_of_pointAction (f : E ⟶ E) [IsMonHom f]
    (a : AddMonoid.End P)
    (acts : ∀ x : P, ((Wₖ).projModelPointsEquiv.symm x).val ≫
      (constantProjectiveEndBaseChange (k := k) (K := K) f).left =
      ((Wₖ).projModelPointsEquiv.symm (a x)).val) :
    LinearMap.trace Q (Q ⊗[R] T (Gp (k := k) (K := K) E))
        ((tateModule.map (onGeometricPoints (k := k) (K := K) f)).baseChange Q) =
      algebraMap R Q (LinearMap.trace R (T P) (tateModule.map a)) := by
  let e := tateModule.congr (ℓ := 2) (constantProjectiveGeoPoints (l := k) (K := K))
  obtain ⟨b⟩ := Supersingular.rank_two (K := K)
  let c := e.symm.trans b
  have : Module.Free R (T (Gp (k := k) (K := K) E)) := Module.Free.of_equiv c.symm
  have : Module.Finite R (T (Gp (k := k) (K := K) E)) := Module.Finite.equiv c.symm
  rw [LinearMap.trace_baseChange, trace_constantProjectiveEnd_eq_of_pointAction (k := k) (K := K) f a acts]

/-- The trace of the rational Tate action is the image of the geometric integral trace. -/
theorem trace_constantProjectiveEnd_baseChange_eq (f : E ⟶ E) [IsMonHom f] :
    LinearMap.trace Q (Q ⊗[R] T (Gp (k := k) (K := K) E))
        ((tateModule.map (onGeometricPoints (k := k) (K := K) f)).baseChange Q) =
      algebraMap R Q (LinearMap.trace R (T P)
        (tateModule.map (projectiveEndOnAffine (Wₖ) (constantProjectiveEndBaseChange (k := k) (K := K) f)))) :=
  trace_constantProjectiveEnd_baseChange_eq_of_pointAction (k := k) (K := K) f _
    (projectiveEndOnAffine_section (Wₖ) (constantProjectiveEndBaseChange (k := k) (K := K) f))

/-- Rationality of the traces of actual projective geometric endomorphisms
implies rationality for every actual ground endomorphism of the constant curve. -/
theorem trace_constantProjectiveEnd_rational (f : E ⟶ E) [IsMonHom f]
    (geometric_trace : ∀ (g : Eₖ ⟶ Eₖ) (hg : IsMonHom g),
      letI := hg
      ∃ z : ℤ, LinearMap.trace R (T P) (tateModule.map (projectiveEndOnAffine (Wₖ) g)) = (z : R)) :
    ∃ r : ℚ, algebraMap ℚ Q r = LinearMap.trace Q (Q ⊗[R] T (Gp (k := k) (K := K) E))
      ((tateModule.map (onGeometricPoints (k := k) (K := K) f)).baseChange Q) := by
  obtain ⟨z, hz⟩ := geometric_trace (constantProjectiveEndBaseChange (k := k) (K := K) f) inferInstance
  refine ⟨(z : ℚ), ?_⟩
  rw [trace_constantProjectiveEnd_baseChange_eq (k := k) (K := K) f, hz,
    map_intCast, map_intCast]

end
end Fpt.MilneConstant.ShaTate
