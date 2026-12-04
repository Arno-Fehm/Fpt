import Fpt.References.MilneConstant.QuotientIsogenies
import Fpt.References.MilneConstant.TateGraphIsogenies

/-! Identification of the geometric points of the abelian graph quotient
with the abstract quotient used in the compactness argument. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
universe u
noncomputable section
variable {k K : Type u} [Field k] [CharP k 3] [Field K] [Algebra k K] [IsAlgClosed K] [IsSepClosure k K]
variable {A B C : Over (Spec (.of k))} [GrpObj A] [GrpObj B] [GrpObj C]

def onGeometricPoints (f : A ⟶ B) [IsMonHom f] : Gp (K:=K) A →+ Gp (K:=K) B where
  toFun x := Additive.ofMul (x.toMul ≫ f)
  map_zero' := MonObj.one_comp f
  map_add' x y := MonObj.mul_comp x.toMul y.toMul f

def productGeometricPoints : (Gp (K:=K) A × Gp (K:=K) B) ≃+ Gp (K:=K) (A ⊗ B) where
  toFun x := Additive.ofMul (lift x.1.toMul x.2.toMul)
  invFun x := (Additive.ofMul (x.toMul ≫ fst A B),Additive.ofMul (x.toMul ≫ snd A B))
  left_inv x := Prod.ext (congrArg Additive.ofMul (lift_fst x.1.toMul x.2.toMul))
    (congrArg Additive.ofMul (lift_snd x.1.toMul x.2.toMul))
  right_inv x := congrArg Additive.ofMul (lift_comp_fst_snd x.toMul)
  map_add' x y := by
    apply Additive.toMul.injective
    change lift (x.1.toMul * y.1.toMul) (x.2.toMul * y.2.toMul)=
      lift x.1.toMul x.2.toMul * lift y.1.toMul y.2.toMul
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.mul_comp]

theorem surjective_onGeometricPoints (q : A ⟶ B) [IsMonHom q] [IsFinite q.left] [Surjective q.left] :
    Function.Surjective (onGeometricPoints (K:=K) q) := by
  intro y
  obtain ⟨x,hx⟩ := exists_comp_eq_of_isFinite_of_surjective (K:=K) q.left y.toMul.left
  exact ⟨Additive.ofMul (Over.homMk x (by rw [←q.w,←Category.assoc,hx,Over.w])),Over.OverMorphism.ext hx⟩

variable {J E : Over (Spec (.of k))} [GrpObj J] [IsAbelianVariety J] [GrpObj E] [IsAbelianVariety E]
variable [IsAbelianVariety B] (u : T (Gp (K:=K) J) →ₗ[ℤ_[2]] T (Gp (K:=K) E)) (n : ℕ)
variable (i : torsionSubgroupScheme J (2^n) ⟶ J⊗E) [IsMonHom i] (q : J⊗E ⟶ B) [IsMonHom q]
variable (act : ∀ t, atLevel J n t ≫ i=lift ((t.1 n).toMul) (((u t).1 n).toMul))
variable (ker : IsPullback (snd (torsionSubgroupScheme J (2^n)) (J⊗E)).left (translateBy i).left q.left q.left)

def graphQuotientPoints : Gp (K:=K) J × Gp (K:=K) E →+ Gp (K:=K) B :=
  (onGeometricPoints q).comp productGeometricPoints.toAddMonoidHom

include act ker in
theorem graphQuotientPoints_ker : (graphQuotientPoints (K:=K) q).ker=finiteGraph u n := by
  ext x
  rw [AddMonoidHom.mem_ker]
  rw [←Additive.toMul.injective.eq_iff]
  change lift x.1.toMul x.2.toMul ≫ q=1 ↔ _
  rw [←MonObj.one_comp (X:=GPoint (K:=K)) q,eq_comm,same_quotient_point_iff i q ker]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨t,rfl⟩ := atLevel_surjective J n p
    rw [_root_.one_mul,act] at hp
    refine ⟨t,Prod.ext ?_ ?_⟩
    · change t.1 n=x.1
      exact congrArg Additive.ofMul (by simpa using congrArg (· ≫ fst J E) hp)
    · change (u t).1 n=x.2
      exact congrArg Additive.ofMul (by simpa using congrArg (· ≫ snd J E) hp)
  · rintro ⟨t,rfl⟩
    exact ⟨atLevel J n t,by rw [_root_.one_mul,act];rfl⟩

variable [IsFinite q.left] [Surjective q.left]
include act ker in
def graphQuotientPointsEquiv : Q u n ≃+ Gp (K:=K) B :=
  (QuotientAddGroup.quotientAddEquivOfEq (graphQuotientPoints_ker u n i q act ker).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (graphQuotientPoints (K:=K) q)
      ((surjective_onGeometricPoints q).comp productGeometricPoints.surjective))

theorem graphQuotientPointsEquiv_forward (x : Gp (K:=K) J × Gp (K:=K) E) :
    graphQuotientPointsEquiv u n i q act ker (forward u n x)=graphQuotientPoints q x := rfl

theorem graphQuotientPointsEquiv_reverse (v : B ⟶ J⊗E) [IsMonHom v] (hv : q ≫ v=(𝟙 (J⊗E))^(2^n))
    (x : Q u n) : onGeometricPoints v (graphQuotientPointsEquiv u n i q act ker x)=
      productGeometricPoints (reverse u n x) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (finiteGraph u n) x
  apply Additive.toMul.injective
  change (lift z.1.toMul z.2.toMul ≫ q) ≫ v=_
  rw [Category.assoc,hv,MonObj.comp_pow,Category.comp_id]
  have hr : reverse u n (QuotientAddGroup.mk' _ z)=(2:ℤ)^n • z := rfl
  change _=((productGeometricPoints (reverse u n (QuotientAddGroup.mk' _ z))).toMul)
  rw [hr,map_zsmul]
  norm_cast

end
end Fpt.MilneConstant.TateGraph
