import Fpt.References.MilneConstant.QuasiSectionPointTrace
import Fpt.References.MilneConstant.QuasiSectionFiniteFiber
import Fpt.References.MilneConstant.QuasiSectionNormalField

/-! Generic lifts of a surjective homomorphism after Frobenius and an integer multiple. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.MonObj AlgebraicGeometry
noncomputable section
universe u
variable {k F : Type u} [Field k] [CharP k 3] [Fintype k] [Algebra (ZMod 3) k]
  [Field F] [Algebra k F]

def fieldPointPullback {B C : Type u} [Field B] [Field C] [Algebra k B] [Algebra k C]
    (j : B →ₐ[k] C) : GPoint (k := k) (K := C) ⟶ GPoint (k := k) (K := B) :=
  Over.homMk (Spec.map (CommRingCat.ofHom j.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext t
    exact j.commutes t)

theorem finite_multiple_of_even_frobenius_lifts
    (Z E : Over (Spec (.of k))) [GrpObj Z] [IsAbelianVariety Z]
    [GrpObj E] [IsAbelianVariety E] (f : Z ⟶ E) [IsMonHom f] [Surjective f.left]
    [LocallyOfFiniteType f.left] (p : GPoint (k := k) (K := F) ⟶ E) :
    ∃ (m d : ℕ) (χ : F →ₐ[k] F) (b : GPoint (k := k) (K := F) ⟶ Z),
      0 < d ∧ (∀ x, χ x = x^3^(2*m)) ∧ b ≫ f = (fieldPointPullback χ ≫ p)^d := by
  classical
  obtain ⟨L, hL, aL, fin, z, hz⟩ := finite_extension_point_lift f.left p.left
  letI : Algebra k L := ((algebraMap F L).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨M,m,j,hj⟩ := exists_even_frobenius_into_finite_galois k F L
  have : CharP F 3 := charP_of_injective_algebraMap (algebraMap k F).injective 3
  let χ : F →ₐ[k] F := {
    toRingHom := iterateFrobenius F 3 (2*m)
    commutes' := fun x => by
      apply (algebraMap F M).injective
      change algebraMap F M ((algebraMap k F x)^3^(2*m)) = _
      rw [← hj, ← IsScalarTower.algebraMap_apply k F L, j.commutes,
        ← IsScalarTower.algebraMap_apply k F M] }
  have w : z ≫ Z.hom = Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
    rw [← f.w, ← Category.assoc, hz, Category.assoc, p.w]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl
  let z' : GPoint (k := k) (K := L) ⟶ Z := Over.homMk z w
  let y := fieldPointPullback j ≫ z'
  have eq : y ≫ f = extensionPointMap (S := M) ≫ fieldPointPullback χ ≫ p := by
    apply Over.OverMorphism.ext
    change (Spec.map (CommRingCat.ofHom j.toRingHom) ≫ z) ≫ f.left =
      Spec.map _ ≫ Spec.map _ ≫ p.left
    rw [Category.assoc,hz,← Category.assoc,← Category.assoc,← Spec.map_comp,← Spec.map_comp]
    congr 2
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact hj x
  obtain ⟨b,hb⟩ := exists_multiple_lift_of_galois_point Z E f _ y eq
  exact ⟨m,_,χ,b,Fintype.card_pos,fun _ => rfl,hb⟩

end
end Fpt.MilneConstant.TateGraph
