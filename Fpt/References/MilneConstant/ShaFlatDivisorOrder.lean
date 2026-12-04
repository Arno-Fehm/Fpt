import Fpt.References.MilneConstant.ShaKummerDividedPic
import Fpt.References.MilneConstant.ShaFlatDivisorMap

/-! Orders of rational functions after pullback along a finite flat map of
smooth curves, using the ramification index in the Weil library's divisor
pullback. -/
namespace Fpt.MilneConstant.ShaExt
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Order TopologicalSpace
open IsLocalRing
noncomputable section
universe u

private theorem dvr_hom_ext {R K M : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup M] {π : R} (hπ : Irreducible π)
    (f g : Additive Kˣ →+ M)
    (hu : ∀ a : Rˣ, f (Additive.ofMul (Units.map (algebraMap R K).toMonoidHom a)) =
      g (Additive.ofMul (Units.map (algebraMap R K).toMonoidHom a)))
    (ht : let t := Units.mk0 (algebraMap R K π) ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hπ.ne_zero)
      f (Additive.ofMul t) = g (Additive.ofMul t)) : f = g := by
  let t := Units.mk0 (algebraMap R K π) ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hπ.ne_zero)
  apply AddMonoidHom.ext
  intro x
  obtain ⟨n,a,hn⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ x.toMul.ne_zero
  let b := Units.map (algebraMap R K).toMonoidHom a
  have eq : x = Additive.ofMul b + n • Additive.ofMul t := by
    apply Additive.toMul.injective
    apply Units.ext
    change (x.toMul : K) = (b:K) * ((t^n : Kˣ):K)
    simpa [t,b,Units.smul_def,Algebra.smul_def] using hn
  rw [eq,map_add,map_add,map_zsmul,map_zsmul,hu,ht]

variable {k : Type u} [Field k] {C X : Scheme.{u}} [C.Over (Spec (.of k))] [X.Over (Spec (.of k))]
  [IsIntegral C] [IsIntegral X] [IsNoetherian C] [IsNoetherian X]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  (q : C ⟶ X) [IsFinite q] [Flat q]

/-- Naturality of the map from a local ring into the function field. -/
theorem flat_divisorFunctionFieldMap_stalk (x : C) (a : X.presheaf.stalk (q x)) :
    q.divisorFunctionFieldMap q.divisor_genericPoint_of_flat (algebraMap _ X.functionField a) =
      algebraMap _ C.functionField (q.stalkMap x a) := by
  have h := q.stalkSpecializes_stalkMap_apply (genericPoint C) x (genericPoint_specializes x) a
  refine Eq.trans ?_ h
  change q.stalkMap _ (X.presheaf.stalkSpecializes (specializes_of_eq q.divisor_genericPoint_of_flat)
    (X.presheaf.stalkSpecializes (genericPoint_specializes (q x)) a)) = _
  rw [TopCat.Presheaf.stalkSpecializes_comp_apply]

private def orderCoeff (Y : Scheme.{u}) [IsIntegral Y] [IsNoetherian Y] (y : closedPoints Y) :
    Additive Y.functionFieldˣ →+ ℤ where
  toFun a := Y.div a y
  map_zero' := by simp
  map_add' a b := by simp

private theorem stalkUnit_ord {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {y : Y} (hy : coheight y = 1) (a : (Y.presheaf.stalk y)ˣ) :
    Y.ord (algebraMap _ Y.functionField (a : Y.presheaf.stalk y)) y = 0 := by
  have : Ring.KrullDimLE 1 (Y.presheaf.stalk y) := krullDimLE_of_coheight_le hy.le
  rw [Scheme.ord_eq_iff hy (a.isUnit.map (algebraMap _ Y.functionField)).ne_zero]
  exact Ring.ordFrac_of_isUnit a.isUnit

include k in
/-- The valuation of the pulled-back rational function is multiplied by
the ramification index at the chosen point. -/
theorem flat_pullback_ord (P : closedPoints C) (a : X.functionFieldˣ) :
    C.ord (q.divisorFunctionFieldMap q.divisor_genericPoint_of_flat (a:X.functionField)) P.val =
      X.ord (a:X.functionField) (q P.val) * q.divisorRamificationIndex P.val := by
  let Q : closedPoints X := ⟨q P.val, q.divisor_isClosed_image P.property⟩
  let R := X.presheaf.stalk (q P.val)
  let H := (q.divisorFunctionFieldMap q.divisor_genericPoint_of_flat).hom
  have hx := coheight_eq_one_of_isClosed (C ↘ Spec (.of k)) P.property
  have hy := coheight_eq_one_of_isClosed (X ↘ Spec (.of k)) Q.property
  have := isDiscreteValuationRing_stalk_of_coheight_eq_one (X ↘ Spec (.of k)) hy
  let π := Classical.epsilon (fun t : R => maximalIdeal R = Ideal.span {t})
  have hπ : Irreducible π := by
    apply (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2
    apply Classical.epsilon_spec (p:=fun t : R => maximalIdeal R = Ideal.span {t})
    obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible (R:=R)
    exact ⟨t,(IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 ht⟩
  let F := (orderCoeff C P).comp (Units.map H.toMonoidHom).toAdditive
  let e := q.divisorRamificationIndex P.val
  let G := e • orderCoeff X Q
  have eq : F = G := by
    apply dvr_hom_ext hπ
    · intro u
      change C.ord (H (algebraMap R X.functionField (u:R))) P.val = e • X.ord (algebraMap R X.functionField (u:R)) Q.val
      rw [stalkUnit_ord hy u,smul_zero,flat_divisorFunctionFieldMap_stalk]
      exact stalkUnit_ord hx (Units.map (q.stalkMap P.val).hom.toMonoidHom u)
    · dsimp only
      change C.ord (H (algebraMap R X.functionField π)) P.val = e • X.ord (algebraMap R X.functionField π) Q.val
      have h1 : X.ord (algebraMap R X.functionField π) Q.val = 1 := by
        have : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le hy.le
        rw [Scheme.ord_eq_iff hy ((map_ne_zero_iff _ (IsFractionRing.injective R X.functionField)).2 hπ.ne_zero)]
        exact Ring.ordFrac_irreducible hπ
      rw [h1, zsmul_eq_mul, mul_one, flat_divisorFunctionFieldMap_stalk]
      rfl
  have value := DFunLike.congr_fun eq (Additive.ofMul a)
  change C.ord (H (a:X.functionField)) P.val = e • X.ord (a:X.functionField) Q.val at value
  exact value.trans (by simp [zsmul_eq_mul,mul_comm,e,Q])

include k in
theorem flat_pullback_principal (a : Additive X.functionFieldˣ) :
    Divisor.flatPullback q (X.div a) =
      C.div (Additive.ofMul (Units.map (q.divisorFunctionFieldMap q.divisor_genericPoint_of_flat).hom.toMonoidHom a.toMul)) := by
  ext P
  rw [Divisor.flatPullback_apply,div_apply,div_apply]
  exact (flat_pullback_ord (k:=k) q P a.toMul).symm

end
end Fpt.MilneConstant.ShaExt
