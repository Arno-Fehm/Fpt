import Fpt.References.MilneConstant.FiniteEtaleRealization
import Fpt.References.MilneConstant.TranslationRelation
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-! Equivariant homomorphisms of the geometric groups of finite étale
group schemes are induced by actual group scheme homomorphisms. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CartesianMonoidalCategory MonoidalCategory MonObj
universe u
noncomputable section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsSepClosure k K] [IsSepClosed K]
abbrev GPoint := Over.mk (ξ k K)

/-- The absolute Galois action on a geometric point is precomposition with
this map on its residue field. -/
def geometricBaseAut (σ : K ≃ₐ[k] K) : GPoint (k:=k) (K:=K) ⟶ GPoint (k:=k) (K:=K) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (σ : K →+* K))) (by
    change Spec.map _ ≫ Spec.map _=Spec.map _
    rw [← Spec.map_comp]; congr 1; ext a; exact σ.commutes a)

theorem finiteEtale_ext_points {X Y : Over (Spec (.of k))} [IsFiniteEtale X.hom] [IsFiniteEtale Y.hom]
    {f g : X ⟶ Y} (h : ∀ x : GPoint (k:=k) (K:=K) ⟶ X, x ≫ f=x ≫ g) : f=g := by
  let F := FiniteEtale.forget (Spec (.of k))
  let X' := FiniteEtale.mk X.hom
  let Y' := FiniteEtale.mk Y.hom
  let f' : X' ⟶ Y' := F.preimage f
  let g' : X' ⟶ Y' := F.preimage g
  have hf : F.map f'=f := F.map_preimage _
  have hg : F.map g'=g := F.map_preimage _
  rw [←hf,←hg]; apply congrArg F.map
  apply (fib k K).map_injective; ext x
  apply (fiberObjEquivHom (ξ k K) Y').injective
  rw [←fiberObjEquivHom_naturality,←fiberObjEquivHom_naturality]
  change _ ≫ F.map f' = _ ≫ F.map g'
  rw [hf,hg]; apply h

theorem finiteEtale_realizes_group_map {X Y : Over (Spec (.of k))}
    [IsFiniteEtale X.hom] [IsFiniteEtale Y.hom] [GrpObj X] [GrpObj Y]
    (f : (GPoint (k:=k) (K:=K) ⟶ X) →* (GPoint (k:=k) (K:=K) ⟶ Y))
    (eqv : ∀ σ x, f (geometricBaseAut σ ≫ x)=geometricBaseAut σ ≫ f x) :
    ∃ h : X ⟶ Y, IsMonHom h ∧ ∀ x, x ≫ h=f x := by
  let X' := FiniteEtale.mk X.hom
  let Y' := FiniteEtale.mk Y.hom
  have he (σ : K ≃ₐ[k] K) (x : GPoint (k:=k) (K:=K) ⟶ X'.toComma) :
      f (σ • x)=σ • (show GPoint (k:=k) (K:=K) ⟶ Y'.toComma from f x) := eqv σ x
  obtain ⟨h,hh⟩ := realizes_geometric_map (X:=X') (Y:=Y') f he
  let v : X ⟶ Y := h.hom
  have agrees (x : GPoint (k:=k) (K:=K) ⟶ X) : x ≫ v=f x := hh x
  refine ⟨v,?_,agrees⟩
  have : IsFiniteEtale (𝟙_ (Over (Spec (.of k)))).hom :=
    @IsFiniteEtale.mk _ _ (𝟙 (Spec (.of k))) inferInstance inferInstance
  have : IsFiniteEtale (X⊗X).hom := by rw [Over.tensorObj_hom]; infer_instance
  constructor
  · apply finiteEtale_ext_points (K:=K)
    intro p
    have oneX : p ≫ η[X] = 1 := by rw [Hom.one_def,toUnit_unique p]
    have oneY : p ≫ η[Y] = 1 := by rw [Hom.one_def,toUnit_unique p]
    rw [←Category.assoc,oneX,agrees,f.map_one,oneY]
  · apply finiteEtale_ext_points (K:=K)
    intro z
    have mulX : z ≫ μ[X]=(z ≫ fst X X)*(z ≫ snd X X) := by
      rw [Hom.mul_def,←comp_lift,lift_fst_snd,Category.comp_id]
    have after : z ≫ (v ⊗ₘ v) ≫ μ[Y] =
        ((z ≫ fst X X) ≫ v)*((z ≫ snd X X) ≫ v) := by
      rw [Hom.mul_def,←Category.assoc]
      apply congrArg (· ≫ μ[Y])
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [←Category.assoc,mulX,agrees,f.map_mul,after,agrees,agrees]

end
end Fpt.MilneConstant.TateGraph
