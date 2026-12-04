import Fpt.References.MilneConstant.ShaTatePicardPullbacks
import Fpt.References.MilneConstant.ShaSupersingularTargets

/-! The two coordinate automorphisms suffice for the integral Tate
endomorphism argument when they act on the elliptic curve's line bundles. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme AddCommGroup
noncomputable section
attribute [local instance] Classical.decEq modelClassOver modelClassCurve modelClassSmooth modelClassProper modelClassNoetherian
local notation "R" => ℤ_[2]
local notation "T" => tateModule 2
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Endomorphisms of the elliptic source preserving a prescribed space
of Tate homomorphisms by precomposition. -/
def pullbackStabilizer (S : Submodule R (T A →ₗ[R] T B)) : Subring (AddMonoid.End A) where
  carrier := {g | ∀ L ∈ S, L.comp (tateModule.map g) ∈ S}
  one_mem' := fun L h => h
  mul_mem' := fun {_ _} hf hg L h => hg _ (hf L h)
  zero_mem' := by
    intro L _
    have eq : L.comp (tateModule.map (0 : AddMonoid.End A)) = 0 := LinearMap.ext (fun _ => L.map_zero)
    rw [eq]
    exact S.zero_mem
  add_mem' := by
    intro f g hf hg L h
    have eq : L.comp (tateModule.map (f+g)) = L.comp (tateModule.map f) + L.comp (tateModule.map g) :=
      LinearMap.ext (fun x => L.map_add (tateModule.map f x) (tateModule.map g x))
    rw [eq]
    exact S.add_mem (hf L h) (hg L h)
  neg_mem' := by
    intro f hf L h
    have eq : L.comp (tateModule.map (-f)) = -L.comp (tateModule.map f) :=
      LinearMap.ext (fun x => L.map_neg (tateModule.map f x))
    rw [eq]
    exact S.neg_mem (hf L h)

variable {k : Type} [Field k] [IsAlgClosed k]
variable (W : WeierstrassCurve k) [W.IsElliptic]
variable (Y : AlgebraicCurve.CurveModel k W.toAffine.FunctionField)
variable (C : Scheme.{0}) [C.Over (Spec (.of k))]
local notation "E" => W.toAffine.Point

theorem pullbackSpan_precompose (g : E →+ E) (α : Y.C ⟶ Y.C) [IsDominant α] [α.IsOver (Spec (.of k))]
    (acts : ∀ P : E, (Pic.mapHom α).toAdditive ((ellipticPointPicard W Y P).val) =
      (ellipticPointPicard W Y (g P)).val) :
    g ∈ pullbackStabilizer (picardPullbackSpan W Y C) := by
  let pre : (T (E) →ₗ[R] T (Additive C.Pic)) →ₗ[R] (T (E) →ₗ[R] T (Additive C.Pic)) :=
    { toFun := fun L => L.comp (tateModule.map g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change picardPullbackSpan W Y C ≤ (picardPullbackSpan W Y C).comap pre
  apply Submodule.span_le.mpr
  rintro _ ⟨q,rfl⟩
  let : IsDominant q.val := q.property.1
  let : q.val.IsOver (Spec (.of k)) := q.property.2
  let q' : ellipticMaps W Y C := ⟨q.val ≫ α,inferInstance,inferInstance⟩
  apply Submodule.subset_span
  refine ⟨q',LinearMap.ext (fun x => Subtype.ext (funext fun n => ?_))⟩
  change (Pic.mapHom (q.val ≫ α)).toAdditive ((ellipticPointPicard W Y (x.val n)).val) =
    (Pic.mapHom q.val).toAdditive ((ellipticPointPicard W Y (g (x.val n))).val)
  rw [← acts]
  exact congrArg Additive.ofMul (Pic.map_comp _ _ _)

end
end Fpt.MilneConstant.ShaTate
