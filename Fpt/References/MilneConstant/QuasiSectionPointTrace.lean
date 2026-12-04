import Fpt.References.MilneConstant.QuotientTateComparison
import Fpt.References.MilneConstant.ShaGenericFieldPoint

/-! Tracing a preimage of a generic point over a finite Galois extension. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.MonObj AlgebraicGeometry
noncomputable section
universe u
variable {k F S : Type u} [Field k] [Field F] [Field S] [Algebra k F] [Algebra F S]
  [Algebra k S] [IsScalarTower k F S]

def extensionPointMap : GPoint (k := k) (K := S) ⟶ GPoint (k := k) (K := F) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap F S))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext t
    exact (IsScalarTower.algebraMap_apply k F S t).symm)

private theorem action_product (g s : Gal(S/F)) :
    geometricBaseAut (g.restrictScalars k) ≫ geometricBaseAut (s.restrictScalars k) =
      geometricBaseAut ((g*s).restrictScalars k) := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  rfl

private theorem action_extensionPointMap (g : Gal(S/F)) :
    geometricBaseAut (g.restrictScalars k) ≫ extensionPointMap (k := k) =
      extensionPointMap (k := k) (F := F) (S := S) := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  ext t
  exact g.commutes t

variable (Z E : Over (Spec (.of k))) [GrpObj Z] [IsAbelianVariety Z]
  [GrpObj E] [IsAbelianVariety E]

/-- A lift over a finite Galois extension gives a ground-field lift of
a nonzero integer multiple. This applies with F the elliptic function field. -/
theorem exists_multiple_lift_of_galois_point [FiniteDimensional F S] [IsGalois F S]
    (f : Z ⟶ E) [IsMonHom f] (p : GPoint (k := k) (K := F) ⟶ E)
    (z : GPoint (k := k) (K := S) ⟶ Z)
    (lift : z ≫ f = extensionPointMap (k := k) ≫ p) :
    ∃ b : GPoint (k := k) (K := F) ⟶ Z, b ≫ f = p ^ Fintype.card (Gal(S/F)) := by
  classical
  let e := extensionPointMap (k := k) (F := F) (S := S)
  let a (s : Gal(S/F)) := geometricBaseAut (s.restrictScalars k)
  let t := ∑ s : Gal(S/F), pointAction Z (s.restrictScalars k) (Additive.ofMul z)
  have inv (g : Gal(S/F)) : a g ≫ t.toMul = t.toMul := by
    change (pointAction Z (g.restrictScalars k) t).toMul = _
    apply congrArg Additive.toMul
    dsimp only [t]
    rw [map_sum]
    change (∑ s : Gal(S/F), Additive.ofMul (a g ≫ a s ≫ z)) = _
    simp_rw [← Category.assoc, show ∀ s, a g ≫ a s = a (g*s) from action_product g]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun s => Additive.ofMul (a s ≫ z))
  obtain ⟨b,hb⟩ := ShaTate.descend_fixed_scheme_point (K := F) t.toMul.left
    (fun g => congrArg (fun h => Over.Hom.left h) (inv g))
  have : Epi e.left := ShaTate.field_extension_spec_epi (K := F) (S := S)
  let b' : GPoint (k := k) (K := F) ⟶ Z := Over.homMk b (by
    apply (cancel_epi e.left).mp
    rw [← Category.assoc]
    exact (congrArg (· ≫ Z.hom) hb).trans (t.toMul.w.trans e.w.symm))
  have eb : e ≫ b' = t.toMul := Over.OverMorphism.ext hb
  refine ⟨b',Over.OverMorphism.ext ((cancel_epi e.left).mp ?_)⟩
  change (e ≫ b' ≫ f).left = (e ≫ p ^ _).left
  apply congrArg Over.Hom.left
  rw [← Category.assoc, eb, MonObj.comp_pow]
  change ((onGeometricPoints (K := S) f) t).toMul = _
  rw [show (onGeometricPoints (K := S) f) t =
      ∑ _s : Gal(S/F), Additive.ofMul (e ≫ p) by
    dsimp only [t]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro s _
    apply Additive.toMul.injective
    change (a s ≫ z) ≫ f = e ≫ p
    rw [Category.assoc, lift, ← Category.assoc, action_extensionPointMap]]
  simp

end
end Fpt.MilneConstant.TateGraph
