import Fpt.References.MilneConstant.FiniteTorsionGraphScheme
import Fpt.References.MilneConstant.TateGraphQuotient

/-! Reduction of a geometric Tate homomorphism to a Galois-equivariant
homomorphism of the finite torsion group schemes. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open AddCommGroup
universe u
noncomputable section
variable {k K : Type u} [Field k] [CharP k 3] [Field K] [Algebra k K] [IsAlgClosed K] [IsSepClosure k K]
abbrev Gp (A : Over (Spec (.of k))) := Additive (GPoint (k:=k) (K:=K) ⟶ A)
local notation "R" => ℤ_[2]
variable (J E : Over (Spec (.of k))) [GrpObj J] [IsAbelianVariety J] [GrpObj E] [IsAbelianVariety E]

def pointAction (σ : K ≃ₐ[k] K) : Gp (K:=K) J →+ Gp (K:=K) J where
  toFun x := Additive.ofMul (geometricBaseAut σ ≫ x.toMul)
  map_zero' := by change geometricBaseAut σ ≫ (1 : GPoint ⟶ J)=1; simp
  map_add' x y := by change geometricBaseAut σ ≫ (x.toMul*y.toMul)=_; rw [MonObj.comp_mul];rfl

theorem divides_geometric_two (x : Gp (K:=K) J) : ∃ y : Gp (K:=K) J, (2:ℤ) • y=x := by
  have := isIsogeny_npow_id (A:=J) 2 (by decide)
  have := IsIsogeny.isFinite (𝟙 J ^ 2)
  have := surjective_npow_id J 2 (by decide)
  obtain ⟨y,hy⟩ := exists_comp_eq_of_isFinite_of_surjective (K:=K) (𝟙 J ^ 2).left x.toMul.left
  let a : GPoint (k:=k) (K:=K) ⟶ J := Over.homMk y (by rw [←Over.w (𝟙 J ^ 2),←Category.assoc,hy,Over.w x.toMul])
  refine ⟨Additive.ofMul a,?_⟩
  change a^2=x.toMul
  rw [←Category.comp_id a,←MonObj.comp_pow]
  exact Over.OverMorphism.ext hy

/-- The point of the represented `2^n`-torsion read from its Tate system. -/
def atLevel (n : ℕ) (t : T (Gp (K:=K) J)) : GPoint (k:=k) (K:=K) ⟶ torsionSubgroupScheme J (2^n) :=
  torsionByPointsEquiv J (2^n) _ ⟨t.1 n,by
    change (↑(2^n:ℕ):ℤ) • t.1 n=0
    push_cast; exact tateModule.pow_zsmul_coe t n⟩

theorem atLevel_ι (n : ℕ) (t : T (Gp (K:=K) J)) :
    atLevel J n t ≫ torsionSubgroupScheme.ι J _ = (t.1 n).toMul := torsionByPointsEquiv_comp_ι .. 

theorem atLevel_add (n : ℕ) (s t : T (Gp (K:=K) J)) :
    atLevel J n (s+t)=atLevel J n s * atLevel J n t := by
  apply (cancel_mono (torsionSubgroupScheme.ι J (2^n))).mp
  rw [MonObj.mul_comp,atLevel_ι,atLevel_ι,atLevel_ι]; rfl

theorem atLevel_surjective (n : ℕ) : Function.Surjective (atLevel (K:=K) J n) := by
  intro x
  let a := (torsionByPointsEquiv J (2^n) (GPoint (k:=k) (K:=K))).symm x
  have ha : (2:ℤ)^n • a.val=0 := by
    have eq : (↑(2^n:ℕ):ℤ) • a.val=0 := a.2; simpa using eq
  obtain ⟨t,ht⟩ := tateModule.surjective_toTorsionBy (divides_geometric_two J) n ⟨a.val,ha⟩
  refine ⟨t,?_⟩
  apply (torsionByPointsEquiv J (2^n) _).symm.injective
  change (torsionByPointsEquiv J (2^n) _).symm ((torsionByPointsEquiv J (2^n) _) _)=a
  rw [Equiv.symm_apply_apply]
  exact Subtype.ext (congrArg Subtype.val ht)

theorem atLevel_action (n : ℕ) (σ : K ≃ₐ[k] K) (t : T (Gp (K:=K) J)) :
    atLevel J n (tateModule.map (pointAction J σ) t)=geometricBaseAut σ ≫ atLevel J n t := by
  apply (cancel_mono (torsionSubgroupScheme.ι J (2^n))).mp
  rw [atLevel_ι,Category.assoc,atLevel_ι];rfl

variable (u : T (Gp (K:=K) J) →ₗ[R] T (Gp (K:=K) E))

private theorem reduction_well_defined (n : ℕ) {s t : T (Gp (K:=K) J)} (h : atLevel J n s=atLevel J n t) :
    atLevel E n (u s)=atLevel E n (u t) := by
  apply (cancel_mono (torsionSubgroupScheme.ι E (2^n))).mp
  rw [atLevel_ι,atLevel_ι]
  have hc := congrArg (· ≫ torsionSubgroupScheme.ι J (2^n)) h
  rw [atLevel_ι,atLevel_ι] at hc
  exact congrArg Additive.toMul (map_coordinate_congr u (congrArg Additive.ofMul hc))

/-- Every Tate homomorphism induces a genuine homomorphism on the
geometric points of the represented finite torsion groups. -/
def reduction (n : ℕ) : (GPoint (k:=k) (K:=K) ⟶ torsionSubgroupScheme J (2^n)) →*
      (GPoint (k:=k) (K:=K) ⟶ torsionSubgroupScheme E (2^n)) := by
  let lift := Function.surjInv (atLevel_surjective (K:=K) J n)
  have hl (x) : atLevel J n (lift x)=x := Function.rightInverse_surjInv _ x
  let g x := atLevel E n (u (lift x))
  have calc_at (t : T (Gp (K:=K) J)) : g (atLevel J n t)=atLevel E n (u t) :=
    reduction_well_defined J E u n (hl _)
  apply MonoidHom.mk' g
  intro x y
  obtain ⟨s,rfl⟩ := atLevel_surjective J n x
  obtain ⟨t,rfl⟩ := atLevel_surjective J n y
  rw [←atLevel_add,calc_at,calc_at,calc_at,map_add,atLevel_add]

theorem reduction_atLevel (n : ℕ) (t : T (Gp (K:=K) J)) : reduction J E u n (atLevel J n t)=atLevel E n (u t) :=
  reduction_well_defined J E u n (Function.rightInverse_surjInv (atLevel_surjective J n) _)

theorem reduction_equivariant (n : ℕ)
    (comm : ∀ σ t, u (tateModule.map (pointAction J σ) t)=tateModule.map (pointAction E σ) (u t))
    (σ : K ≃ₐ[k] K) (x : GPoint (k:=k) (K:=K) ⟶ torsionSubgroupScheme J (2^n)) :
    reduction J E u n (geometricBaseAut σ ≫ x)=geometricBaseAut σ ≫ reduction J E u n x := by
  obtain ⟨t,rfl⟩ := atLevel_surjective J n x
  rw [←atLevel_action,reduction_atLevel,reduction_atLevel,comm,atLevel_action]

end
end Fpt.MilneConstant.TateGraph
