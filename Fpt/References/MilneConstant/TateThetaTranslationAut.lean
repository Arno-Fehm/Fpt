import Fpt.References.MilneConstant.TateThetaLevel

/-! Scheme automorphisms supplied by translations in the theta group. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj

universe u
noncomputable section

variable {k : Type u} [Field k]
variable (A : Over (Spec (.of k))) [GrpObj A]

/-- Translation gives an automorphism of the underlying scheme, encoded as its inverse
in the automorphism group to agree with the order of composition of lifted maps. -/
def thetaTranslationAut : (𝟙_ (Over (Spec (.of k))) ⟶ A) →* Aut A.left where
  toFun x := .of
    { hom := (translateSection x⁻¹).left
      inv := (translateSection x).left
      hom_inv_id := by
        rw [← Over.comp_left, translateSection_comp, inv_mul_cancel, translateSection_one, Over.id_left]
      inv_hom_id := by
        rw [← Over.comp_left, translateSection_comp, mul_inv_cancel, translateSection_one, Over.id_left] }
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    change (translateSection ((1 : 𝟙_ (Over (Spec (.of k))) ⟶ A)⁻¹)).left = 𝟙 A.left
    rw [inv_one, translateSection_one, Over.id_left]
  map_mul' x y := by
    apply Aut.ext
    apply Iso.ext
    change (translateSection (x * y)⁻¹).left =
      (translateSection y⁻¹).left ≫ (translateSection x⁻¹).left
    rw [mul_inv_rev, ← Over.comp_left, translateSection_comp]

@[simp] theorem thetaTranslationAut_inv (x : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    (thetaTranslationAut A x).asIso.inv = (translateSection x).left := rfl

end
end Fpt.MilneConstant
