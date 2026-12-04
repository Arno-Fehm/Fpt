import Fpt.References.MilneConstant.ShaPicardTateJacobian

/-! Equivariance of the integral Picard comparison for the Jacobian over
the field of constants of the arithmetic curve. -/
namespace Fpt.MilneConstant.ShaExt
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj AlgebraicGeometry
open AlgebraicGeometry.Scheme AddCommGroup
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
  {C : Scheme.{u}} [C.Over (Spec (.of K))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))] [IsProper (C ↘ Spec (.of K))]

/-- The descended comparison and the geometric representation use the same
degree-zero line bundle to define a point. -/
structure DescendedJacobianNormalization {C₀ : Scheme.{u}} [C₀.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C₀ ↘ Spec (.of k))] [IsProper (C₀ ↘ Spec (.of k))]
    (p : C ⟶ C₀)
    (hC : IsPullback p (C ↘ Spec (.of K)) (C₀ ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    {J : Over (Spec (.of k))} [CommGrpObj J]
    (r : (picardFunctorDegree (C₀ ↘ Spec (.of k)) 0).obj.RepresentableBy J)
    (e : picardZero K C ≃* (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ J)) where
  /-- The representation over the algebraic closure. -/
  rK : (picardFunctorDegree (C ↘ Spec (.of K)) 0).obj.RepresentableBy
    (Over.mk (pullback.snd J.hom (Spec.map (CommRingCat.ofHom (algebraMap k K)))))
  /-- Compatibility with the canonical identification of the Picard functors. -/
  baseChange : ∀ (T : Over (Spec (.of K)))
    (y : (picardFunctorDegree (C₀ ↘ Spec (.of k)) 0).obj.obj
      (.op ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj T))),
    rK.homEquiv.symm ((picardFunctorDegreeIsoOfIsPullback p hC 0).hom.app (.op T) y) =
      (Over.mapPullbackAdj _).homEquiv T J (r.homEquiv.symm y)
  /-- The descended point assigned to each individual geometric line bundle. -/
  point : ∀ L, ∃ h, e L = r.homEquiv.symm ((toSheafify (fppfTopology.over (Spec (.of k)))
    (picardSubfunctorDegree (C₀ ↘ Spec (.of k)) 0).toFunctor).app _
      ⟨Pic.map hC.isoPullback.inv L.1, h⟩)

section GeometricPoint

local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "T" => Over.mk (𝟙 (Spec (CommRingCat.of K)))

private def geometricPointOverMap : (Over.map (g)).obj (T) ⟶ Over.mk (g) :=
  Over.homMk (𝟙 _) (by simp)

/-- View a geometric point of the descended Jacobian as a point of its base change. -/
def descendedJacobianGeometricPoint {J : Over (Spec (.of k))} (q : Over.mk (g) ⟶ J) :
    T ⟶ Over.mk (pullback.snd J.hom (g)) :=
  (Over.mapPullbackAdj (g)).homEquiv (T) J (geometricPointOverMap ≫ q)

/-- On the geometric Jacobian the point of a degree-zero line bundle is
represented by that same line bundle on the geometric curve. -/
theorem DescendedJacobianNormalization.geometricPoint {C₀ : Scheme.{u}}
    [C₀.Over (Spec (.of k))] [SmoothOfRelativeDimension 1 (C₀ ↘ Spec (.of k))]
    [IsProper (C₀ ↘ Spec (.of k))] {p : C ⟶ C₀}
    {hC : IsPullback p (C ↘ Spec (.of K)) (C₀ ↘ Spec (.of k)) (g)}
    {J : Over (Spec (.of k))} [CommGrpObj J]
    {r : (picardFunctorDegree (C₀ ↘ Spec (.of k)) 0).obj.RepresentableBy J}
    {e : picardZero K C ≃* (Over.mk (g) ⟶ J)}
    (norm : DescendedJacobianNormalization p hC r e) (L : picardZero K C) :
    ∃ h, norm.rK.homEquiv (descendedJacobianGeometricPoint (e L)) =
      (toSheafify (fppfTopology.over (Spec (.of K)))
        (picardSubfunctorDegree (C ↘ Spec (.of K)) 0).toFunctor).app (.op (T))
        ⟨Pic.map (pullback.fst (C ↘ Spec (.of K)) (𝟙 _)) L.1, h⟩ := by
  let f := C₀ ↘ Spec (.of k)
  let fK := C ↘ Spec (.of K)
  let a := geometricPointOverMap (k := k) (K := K)
  let F := (picardSubfunctorDegree f 0).toFunctor
  let sheafify := toSheafify (fppfTopology.over (Spec (.of k))) F
  obtain ⟨h, point⟩ := norm.point L
  let x : F.obj (.op (Over.mk (g))) := ⟨Pic.map hC.isoPullback.inv L.1, h⟩
  let x' := F.map a.op x
  let z : (picardFunctorDegree f 0).obj.obj (.op (Over.mk (g))) := sheafify.app _ x
  let y : (picardFunctorDegree f 0).obj.obj (.op ((Over.map (g)).obj (T))) :=
    sheafify.app _ x'
  have hz : r.homEquiv (e L) = z :=
    (congrArg r.homEquiv point).trans (Equiv.apply_symm_apply _ _)
  have point' : r.homEquiv.symm y = a ≫ e L := by
    apply r.homEquiv.injective
    calc
      _ = y := Equiv.apply_symm_apply _ _
      _ = (picardFunctorDegree f 0).obj.map a.op z :=
        NatTrans.naturality_apply sheafify a.op x
      _ = (picardFunctorDegree f 0).obj.map a.op (r.homEquiv (e L)) :=
        congrArg ((picardFunctorDegree f 0).obj.map a.op) hz.symm
      _ = _ := (r.homEquiv_comp a (e L)).symm
  have lift : norm.rK.homEquiv (descendedJacobianGeometricPoint (e L)) =
      (picardFunctorDegreeIsoOfIsPullback p hC 0).hom.app (.op (T)) y := by
    apply norm.rK.homEquiv.symm.injective
    calc
      _ = descendedJacobianGeometricPoint (e L) := Equiv.symm_apply_apply _ _
      _ = (Over.mapPullbackAdj (g)).homEquiv (T) J (a ≫ e L) := rfl
      _ = (Over.mapPullbackAdj (g)).homEquiv (T) J (r.homEquiv.symm y) :=
        congrArg ((Over.mapPullbackAdj (g)).homEquiv (T) J) point'.symm
      _ = _ := (norm.baseChange (T) y).symm
  have projections : (pullbackIsoOfIsPullback hC (T)).hom ≫ baseChangeMap f a =
      pullback.fst fK (𝟙 _) ≫ hC.isoPullback.hom := by
    apply pullback.hom_ext
    · simp only [Category.assoc, baseChangeMap_fst]
      exact (pullbackIsoOfIsPullback_hom_fst hC (T)).trans
        (congrArg (fun m => pullback.fst fK (𝟙 _) ≫ m) hC.isoPullback_hom_fst).symm
    · simp only [Category.assoc, baseChangeMap_snd]
      calc
        _ = pullback.snd fK (𝟙 _) ≫ 𝟙 _ :=
          (pullbackIsoOfIsPullback_hom_snd_assoc hC (T) a.left)
        _ = pullback.fst fK (𝟙 _) ≫ fK := pullback.condition.symm
        _ = _ := congrArg (fun m => pullback.fst fK (𝟙 _) ≫ m) hC.isoPullback_hom_snd.symm
  have comp : ((pullbackIsoOfIsPullback hC (T)).hom ≫ baseChangeMap f a) ≫
      hC.isoPullback.inv = pullback.fst fK (𝟙 _) := by
    rw [projections, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have line : Pic.map (pullbackIsoOfIsPullback hC (T)).hom x'.1 =
      Pic.map (pullback.fst fK (𝟙 _)) L.1 := by
    change Pic.map _ (Pic.map (baseChangeMap f a) (Pic.map hC.isoPullback.inv L.1)) = _
    rw [← Pic.map_comp, ← Pic.map_comp, comp]
  have hx' := (pic_map_pullbackIsoOfIsPullback_mem_picardSubfunctorDegree_iff
    p hC 0 (T) x'.1).mpr x'.2
  refine ⟨line ▸ hx', lift.trans ?_⟩
  refine (picardFunctorDegreeIsoOfIsPullback_hom_app_toSheafify
    p hC 0 (T) x'.1 x'.2).trans ?_
  exact congrArg _ (Subtype.ext line)

end GeometricPoint

/-- On the Tate module, the automorphism of the Jacobian's geometric points is
the actual action on rational points induced by a constant-field automorphism.
The normalization identifies the comparison with the Picard representation
on both sides of base change. -/
theorem exists_equivariant_jacobian_tate_normalized
    (ks : Type u) [Field ks] [Algebra k ks] [Algebra ks K] [IsScalarTower k ks K]
    [IsSepClosure k ks] [IsAlgClosure k K] (C₀ : Scheme.{u}) [C₀.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C₀ ↘ Spec (.of k))] [IsProper (C₀ ↘ Spec (.of k))]
    [GeometricallyConnected (C₀ ↘ Spec (.of k))] (p : C ⟶ C₀)
    (hC : IsPullback p (C ↘ Spec (.of K)) (C₀ ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :
    ∃ (J : Over (Spec (.of k))) (_ : CommGrpObj J)
      (r : (picardFunctorDegree (C₀ ↘ Spec (.of k)) 0).obj.RepresentableBy J),
      IsProper J.hom ∧ SmoothOfRelativeDimension (Scheme.arithmeticGenus k C₀) J.hom ∧
      GeometricallyIntegral J.hom ∧ IsPicardZeroMul _ r ∧
      ∃ e : picardZero K C ≃* (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ J),
        ∃ _ : DescendedJacobianNormalization p hC r e,
        ∀ σ : K ≃ₐ[k] K, ∃ γ : C ⟶ C, γ ≫ p = p ∧
          γ ≫ (C ↘ Spec (.of K)) = (C ↘ Spec (.of K)) ≫
            Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) ∧
          ∀ (t : tateModule 2 (Additive C.Pic)) n,
            ((geometricPicardTateEquiv C e (tateModule.map (Scheme.Pic.mapHom γ).toAdditive t)).1 n).toMul =
              specAlgEquivOver σ ≫ ((geometricPicardTateEquiv C e t).1 n).toMul := by
  obtain ⟨J, iJ, r, hP, hS, hG, hr, ⟨rK, baseChange⟩, e, point, action⟩ :=
    exists_jacobian_descent k ks K C₀ _ rfl C p hC
  refine ⟨J,iJ,r,hP,hS,hG,hr,e,⟨rK,baseChange,point⟩,fun σ => ?_⟩
  obtain ⟨γ,hp,hγ,act,ha,he⟩ := action σ
  refine ⟨γ,hp,hγ,fun t n => ?_⟩
  let L : picardZero K C := ⟨(t.1 n).toMul,tate_coord_degree_zero (Scheme.picDegreeHom K C) t n⟩
  rw [geometricPicardTateEquiv_coord, geometricPicardTateEquiv_coord, ← he L]
  exact congrArg e (Subtype.ext (ha L).symm)

/-- The equivariant Tate comparison for callers that only use its action. -/
theorem exists_equivariant_jacobian_tate
    (ks : Type u) [Field ks] [Algebra k ks] [Algebra ks K] [IsScalarTower k ks K]
    [IsSepClosure k ks] [IsAlgClosure k K] (C₀ : Scheme.{u}) [C₀.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C₀ ↘ Spec (.of k))] [IsProper (C₀ ↘ Spec (.of k))]
    [GeometricallyConnected (C₀ ↘ Spec (.of k))] (p : C ⟶ C₀)
    (hC : IsPullback p (C ↘ Spec (.of K)) (C₀ ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :
    ∃ (J : Over (Spec (.of k))) (_ : CommGrpObj J)
      (r : (picardFunctorDegree (C₀ ↘ Spec (.of k)) 0).obj.RepresentableBy J),
      IsProper J.hom ∧ SmoothOfRelativeDimension (Scheme.arithmeticGenus k C₀) J.hom ∧
      GeometricallyIntegral J.hom ∧ IsPicardZeroMul _ r ∧
      ∃ e : picardZero K C ≃* (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ J),
        ∀ σ : K ≃ₐ[k] K, ∃ γ : C ⟶ C, γ ≫ p = p ∧
          γ ≫ (C ↘ Spec (.of K)) = (C ↘ Spec (.of K)) ≫
            Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) ∧
          ∀ (t : tateModule 2 (Additive C.Pic)) n,
            ((geometricPicardTateEquiv C e (tateModule.map (Scheme.Pic.mapHom γ).toAdditive t)).1 n).toMul =
              specAlgEquivOver σ ≫ ((geometricPicardTateEquiv C e t).1 n).toMul := by
  obtain ⟨J,gJ,r,hP,hS,hG,hr,e,_,action⟩ :=
    exists_equivariant_jacobian_tate_normalized ks C₀ p hC
  exact ⟨J,gJ,r,hP,hS,hG,hr,e,action⟩

end
end Fpt.MilneConstant.ShaExt
