import Fpt.References.MilneConstant.TateThetaScalarTransport
import Fpt.References.MilneConstant.TateThetaTranslationAut
import Fpt.References.MilneConstant.ThetaSectionCharacter
import WeilConjectures.AlgebraicGeometry.AbelianVariety.Projective

/-! Symmetrizing a translation action on a line bundle. -/
namespace Fpt.MilneConstant
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj Scheme.Modules
noncomputable section
set_option maxHeartbeats 1500000
universe u
variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A] [IsAbelianVariety A]
variable (H : Subgroup (𝟙_ (Over (Spec (.of k))) ⟶ A)) (L : A.left.Modules)
variable (s : H →* ThetaGroup H L) (hs : Function.RightInverse s (thetaProjection H L))

private theorem inverse_translation (x : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    ι[A] ≫ translateSection x⁻¹ = translateSection x ≫ ι[A] := by
  simp only [translateSection, GrpObj.inv_eq_inv, MonObj.comp_mul, Category.comp_id,
    ← Category.assoc, comp_toUnit, GrpObj.comp_inv, _root_.mul_inv_rev]
  exact mul_comm _ _

/-- The lift of the inverse translation, paired with the original
translation for pullback along inversion. -/
def thetaInversePair : H →* equivariantModuleAut ι[A].left L where
  toFun x := ⟨(thetaTranslationAut A x.val, (s x⁻¹).val.2), by
    change ι[A].left ≫ (s x⁻¹).val.2.asIso.inv.base = (translateSection x.val).left ≫ ι[A].left
    have h := thetaSection_lift_base H L s hs (x⁻¹)
    rw [h]
    exact congrArg Over.Hom.left (inverse_translation x.val)⟩
  map_one' := by apply Subtype.ext; apply Prod.ext <;> simp
  map_mul' x y := by
    apply Subtype.ext
    apply Prod.ext
    · exact map_mul (thetaTranslationAut A) x.val y.val
    · change (s ((x*y)⁻¹)).val.2 = (s x⁻¹).val.2 * (s y⁻¹).val.2
      rw [_root_.mul_inv, map_mul]
      rfl

/-- The two compatible module automorphisms in the symmetrized action. -/
def thetaSymmetricFactors : H →* moduleTensorAutDomain L (overPullback ι[A] L) where
  toFun x := ⟨((s x).val.2, modulePullbackAut ι[A].left L (thetaInversePair H L s hs x)), by
    change (s x).val.2.asIso.inv.base =
      (modulePullbackAut ι[A].left L (thetaInversePair H L s hs x)).asIso.inv.base
    rw [thetaSection_lift_base H L s hs, modulePullbackAut_inv_base]
    rfl⟩
  map_one' := by apply Subtype.ext; apply Prod.ext <;> simp
  map_mul' x y := by apply Subtype.ext; apply Prod.ext <;> simp [map_mul]

private def thetaSectionOfAction (a : H →* Aut (moduleOverScheme L))
    (ha : ∀ x : H, (a x).asIso.inv.base = (translateSection x.val).left) :
    H →* ThetaGroup H L :=
  ((MonoidHom.id H).prod a).codRestrict _ ha

omit [IsAbelianVariety A] in
private theorem thetaSectionOfAction_rightInverse (a : H →* Aut (moduleOverScheme L))
    (ha : ∀ x : H, (a x).asIso.inv.base = (translateSection x.val).left) :
    Function.RightInverse (thetaSectionOfAction H L a ha) (thetaProjection H L) :=
  fun _ => rfl

omit [IsAbelianVariety A] in
private theorem thetaSectionOfAction_moduleAut (a : H →* Aut (moduleOverScheme L))
    (ha : ∀ x : H, (a x).asIso.inv.base = (translateSection x.val).left) (x : H) :
    (thetaSectionOfAction H L a ha x).val.2 = a x := rfl

private def symmetricAction : H →* Aut (moduleOverScheme (L ⊗ overPullback ι[A] L)) :=
  (moduleTensorAut L (overPullback ι[A] L)).comp (thetaSymmetricFactors H L s hs)

private theorem symmetricAction_base (x : H) :
    (symmetricAction H L s hs x).asIso.inv.base = (translateSection x.val).left :=
  (moduleTensorAut_inv_base (thetaSymmetricFactors H L s hs x)).trans
    (thetaSection_lift_base H L s hs x)

/-- Tensor the action of a translation on the bundle with the pullback by
inversion of the action of the inverse translation. -/
def thetaSymmetricSection : H →* ThetaGroup H (L ⊗ overPullback ι[A] L) :=
  thetaSectionOfAction H _ (symmetricAction H L s hs) (symmetricAction_base H L s hs)

theorem thetaSymmetricSection_rightInverse :
    Function.RightInverse (thetaSymmetricSection H L s hs) (thetaProjection H (L ⊗ overPullback ι[A] L)) :=
  thetaSectionOfAction_rightInverse H _ _ (symmetricAction_base H L s hs)

/-- The module automorphism of the canonical section is the tensor of
its two specified factors. -/
theorem thetaSymmetricSection_moduleAut (x : H) :
    (show Aut (moduleOverScheme (L ⊗ overPullback ι[A] L)) from
      (thetaSymmetricSection H L s hs x).val.2) =
      moduleTensorAut L (overPullback ι[A] L) (thetaSymmetricFactors H L s hs x) :=
  thetaSectionOfAction_moduleAut H _ _ (symmetricAction_base H L s hs) x

variable [L.IsInvertible] (t : H →* ThetaGroup H L)
    (ht : Function.RightInverse t (thetaProjection H L))

private theorem thetaSection_moduleRatio (x : H) :
    letI : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
    (s x).val.2⁻¹ * (t x).val.2 = (moduleAt A.left).mapAut L
      (moduleFieldScalar L (thetaSectionCharacter H L s t hs ht x)) := by
  let c := thetaSectionCharacter H L s t hs ht x
  exact (congrArg (fun z : ThetaGroup H L => z.val.2)
    (thetaSectionCharacter_ratio H L s t hs ht x)).symm.trans
      (thetaScalarsEquiv_moduleAut H L c)

private theorem thetaInversePair_ratio (x : H) :
    letI : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
    (thetaInversePair H L s hs x)⁻¹ * thetaInversePair H L t ht x =
      modulePullbackVerticalAut ι[A].left L
        (moduleFieldScalar L (thetaSectionCharacter H L s t hs ht x)⁻¹) := by
  apply Subtype.ext
  apply Prod.ext
  · exact inv_mul_cancel _
  · have h := thetaSection_moduleRatio H L s hs t ht x⁻¹
    rw [map_inv (thetaSectionCharacter H L s t hs ht)] at h
    exact h

private theorem thetaSymmetricFactors_ratio (x : H) :
    letI : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
    let c := thetaSectionCharacter H L s t hs ht x
    let N := overPullback ι[A] L
    (thetaSymmetricFactors H L s hs x)⁻¹ * thetaSymmetricFactors H L t ht x =
      (⟨((moduleAt A.left).mapAut L (moduleFieldScalar L c),
         (moduleAt A.left).mapAut N (moduleFieldScalar N c⁻¹)), rfl⟩ : moduleTensorAutDomain L N) := by
  let : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  let : ι[A].left.IsOver (Spec (.of k)) := ⟨Over.w _⟩
  apply Subtype.ext
  apply Prod.ext
  · exact thetaSection_moduleRatio H L s hs t ht x
  · change (modulePullbackAut ι[A].left L (thetaInversePair H L s hs x))⁻¹ *
        modulePullbackAut ι[A].left L (thetaInversePair H L t ht x) = _
    rw [← map_inv, ← map_mul, thetaInversePair_ratio H L s hs t ht,
      modulePullbackAut_vertical, pullback_mapAut_fieldScalar]

/-- The two characters by which splittings differ cancel after symmetrization. -/
theorem thetaSymmetricSection_unique :
    thetaSymmetricSection H L s hs = thetaSymmetricSection H L t ht := by
  let : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  ext1 x
  apply Subtype.ext
  apply Prod.ext
  · exact (thetaSymmetricSection_rightInverse H L s hs x).trans
      (thetaSymmetricSection_rightInverse H L t ht x).symm
  apply inv_mul_eq_one.mp
  change (moduleTensorAut L (overPullback ι[A] L) _)⁻¹ * moduleTensorAut L (overPullback ι[A] L) _ = 1
  rw [← map_inv, ← map_mul, thetaSymmetricFactors_ratio H L s hs t ht x,
    moduleTensorAut_fieldScalar, mul_inv_cancel, map_one, map_one]

end
end Fpt.MilneConstant
