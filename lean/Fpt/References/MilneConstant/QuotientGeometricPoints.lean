import Fpt.References.MilneConstant.TranslationQuotient
import WeilConjectures.Mathlib.AlgebraicGeometry.AlgClosed.Basic
import WeilConjectures.AlgebraicGeometry.AbelianVariety.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs

/-! The represented quotient by a finite subgroup has the ordinary
quotient of geometric points as its geometric point set. -/
namespace Fpt.MilneConstant.TateGraph
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
universe u
noncomputable section
variable {k : Type u} [Field k] {A H B : Over (Spec (.of k))} [GrpObj A] [GrpObj H]
variable (i : H ⟶ A) [IsMonHom i] (q : A ⟶ B)

theorem same_quotient_point_iff (ker : IsPullback (snd H A).left (translateBy i).left q.left q.left)
    {T : Over (Spec (.of k))} (x y : T ⟶ A) : x ≫ q=y ≫ q ↔ ∃ z : T ⟶ H, x*(z ≫ i)=y := by
  constructor
  · intro eq
    have he : x.left ≫ q.left=y.left ≫ q.left := congrArg (fun z : T ⟶ B => z.left) eq
    let w := ker.lift x.left y.left he
    have hx : w ≫ (snd H A).left=x.left := ker.lift_fst _ _ _
    have hy : w ≫ (translateBy i).left=y.left := ker.lift_snd _ _ _
    let v : T ⟶ H ⊗ A := Over.homMk w (by rw [← Over.w (snd H A),←Category.assoc,hx,Over.w x])
    have vx : v ≫ snd H A=x := Over.OverMorphism.ext hx
    have vy : v ≫ translateBy i=y := Over.OverMorphism.ext hy
    exact ⟨v ≫ fst H A,by rw [←vx,←comp_translateBy,vy]⟩
  · rintro ⟨z,rfl⟩
    let a := lift z x
    have hx : a ≫ snd H A=x := lift_snd _ _
    have hy : a ≫ translateBy i=x*(z ≫ i) := by rw [comp_translateBy,hx,show a ≫ fst H A=z from lift_fst _ _]
    have h : snd H A ≫ q=translateBy i ≫ q := Over.OverMorphism.ext ker.w
    calc x ≫ q = (a ≫ snd H A) ≫ q := congrArg (· ≫ q) hx.symm
         _ = (a ≫ translateBy i) ≫ q := by rw [Category.assoc,h,Category.assoc]
         _ = (x*(z ≫ i)) ≫ q := congrArg (· ≫ q) hy

variable (T : Over (Spec (.of k)))

def subgroupOfPoints : Subgroup (T ⟶ A) := (IsMonHom.monoidHom i T).range

variable [IsAbelianVariety A]
theorem quotient_point_eq (ker : IsPullback (snd H A).left (translateBy i).left q.left q.left)
    (x y : T ⟶ A) : x ≫ q=y ≫ q ↔ QuotientGroup.mk' (subgroupOfPoints i T) x=QuotientGroup.mk' (subgroupOfPoints i T) y := by
  rw [same_quotient_point_iff i q ker,QuotientGroup.mk'_eq_mk']
  constructor
  · rintro ⟨z,hz⟩; exact ⟨z ≫ i,⟨z,rfl⟩,hz⟩
  · rintro ⟨w,⟨z,rfl⟩,hz⟩; exact ⟨z,hz⟩

variable {T}
variable {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
abbrev specPoints := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))

/-- Every geometric point downstairs lifts, and two lifts differ exactly by
a point of the subgroup. This equivalence computes on point representatives. -/
def geometricQuotientEquiv [IsFinite q.left] [Surjective q.left]
    (ker : IsPullback (snd H A).left (translateBy i).left q.left q.left) :
    ((specPoints (k:=k) (K:=K) ⟶ A) ⧸ subgroupOfPoints i _) ≃ (specPoints (k:=k) (K:=K) ⟶ B) := by
  let T := specPoints (k:=k) (K:=K)
  let f : ((T ⟶ A) ⧸ subgroupOfPoints i T) → (T ⟶ B) :=
    Quotient.lift (fun x => x ≫ q) (fun x y h => (quotient_point_eq i q T ker x y).mpr (Quotient.sound h))
  apply Equiv.ofBijective f
  constructor
  · intro x y he
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (subgroupOfPoints i T) x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (subgroupOfPoints i T) y
    exact (quotient_point_eq i q T ker x y).mp he
  · intro y
    obtain ⟨x,hx⟩ := exists_comp_eq_of_isFinite_of_surjective (K:=K) q.left y.left
    let a : T ⟶ A := Over.homMk x (by rw [← Over.w q, ←Category.assoc,hx,Over.w y])
    exact ⟨QuotientGroup.mk' _ a,Over.OverMorphism.ext hx⟩

theorem geometricQuotientEquiv_mk [IsFinite q.left] [Surjective q.left]
    (ker : IsPullback (snd H A).left (translateBy i).left q.left q.left) (x : specPoints (k:=k) (K:=K) ⟶ A) :
    geometricQuotientEquiv i q ker (QuotientGroup.mk' _ x)=x ≫ q := rfl

end
end Fpt.MilneConstant.TateGraph
