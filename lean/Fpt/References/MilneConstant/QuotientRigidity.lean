import Fpt.References.MilneConstant.QuotientModel
import WeilConjectures.AlgebraicGeometry.AbelianVariety.Rigidity

/-! Rigidity on the two coordinate axes of a product of abelian varieties.
It allows the quotient finiteness argument to use plain scheme isomorphisms. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
universe u
noncomputable section
variable {k : Type u} [Field k] {A B : Over (Spec (.of k))} [GrpObj A] [IsAbelianVariety A] [GrpObj B]

private theorem residue_factors_identity (a : (Spec (.of k))) :
    ∃ r : Spec (A.left.residueField (η[A].left a)) ⟶ Spec (.of k),
      A.left.fromSpecResidueField (η[A].left a)=r ≫ η[A].left := by
  let e := η[A].left
  have : IsIso (e.residueFieldMap a) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨(e.residueFieldMap a).hom.injective,fun y => ?_⟩
    obtain ⟨z,rfl⟩ := (Spec (.of k)).residue_surjective a y
    obtain ⟨w,rfl⟩ := e.stalkMap_surjective a z
    refine ⟨A.left.residue (e a) w,?_⟩
    change (A.left.residue (e a) ≫ e.residueFieldMap a) w=_
    rw [Scheme.residue_residueFieldMap];rfl
  refine ⟨inv (Spec.map (e.residueFieldMap a)) ≫ (Spec (.of k)).fromSpecResidueField a,?_⟩
  apply (cancel_epi (Spec.map (e.residueFieldMap a))).mp
  simp only [Category.assoc,IsIso.hom_inv_id_assoc]
  exact e.SpecMap_residueFieldMap_fromSpecResidueField a

theorem rigid_axes (d : A ⊗ A ⟶ B) (h₁ : lift (𝟙 A) (1 : A ⟶ A) ≫ d=1)
    (h₂ : lift (1 : A ⟶ A) (𝟙 A) ≫ d=1) : d=1 := by
  let a := IsLocalRing.closedPoint k
  let e := η[A].left
  let y := e a
  let p := (snd A A).left
  let T := Over.mk (p.fiberι y ≫ (A⊗A).hom)
  let t : T ⟶ A⊗A := Over.homMk (p.fiberι y) rfl
  obtain ⟨r,hr⟩ := residue_factors_identity (A:=A) a
  have fiber_snd : t ≫ snd A A=(1 : T ⟶ A) := by
    apply Over.OverMorphism.ext
    change p.fiberι y ≫ p=T.hom ≫ e
    rw [p.fiber_fac y,hr,←Category.assoc]
    congr 1
    change _=p.fiberι y ≫ (A⊗A).hom
    rw [←Over.w (snd A A),←Category.assoc,p.fiber_fac y,hr,Category.assoc,Category.assoc]
    simp [e]
  have fiber_d : t ≫ d=1 := by
    have ht : t=(t ≫ fst A A) ≫ lift (𝟙 A) (1 : A ⟶ A) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [fiber_snd]
    rw [ht,Category.assoc,h₁,MonObj.comp_one]
  have sub : (Set.range (p.fiberι y ≫ d.left).base).Subsingleton := by
    have eq : p.fiberι y ≫ d.left=T.hom ≫ η[B].left := congrArg (fun w : T ⟶ B => w.left) fiber_d
    rw [eq]
    rintro _ ⟨x,rfl⟩ _ ⟨z,rfl⟩
    exact congrArg η[B].left (Subsingleton.elim (T.hom x) (T.hom z))
  obtain ⟨g,hg⟩ := exists_eq_snd_comp A.hom A.hom B.hom d.left d.w y sub
  have hb : (lift (1 : A ⟶ A) (𝟙 A)).left ≫ d.left=(1 : A ⟶ B).left :=
    congrArg (fun w : A ⟶ B => w.left) h₂
  rw [hg,←Category.assoc] at hb
  have snd_lift : (lift (1 : A ⟶ A) (𝟙 A)).left ≫ p=𝟙 A.left :=
    congrArg (fun w : A ⟶ A => w.left) (lift_snd (1 : A ⟶ A) (𝟙 A))
  rw [show pullback.snd A.hom A.hom=p from rfl,snd_lift,Category.id_comp] at hb
  apply Over.OverMorphism.ext
  rw [hg,hb]
  exact congrArg (fun w : A⊗A ⟶ B => w.left) (MonObj.comp_one (snd A A))

end
end Fpt.MilneConstant.TateGraph
