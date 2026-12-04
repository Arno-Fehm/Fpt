import Fpt.References.PoonenStoll.ProductPullback

/-! A ring map out of the product function field is determined on the
two factors. The ring maps for a product torsor therefore form an action
as soon as they have the prescribed actions on the two factor fields. -/

namespace Fpt.PoonenStoll.ProductPullback
open WeierstrassCurve WeierstrassCurve.Affine EllipticFunction
open scoped WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 850000
variable {K : Type*} [Field K] (W : WeierstrassCurve K)
local notation "F" => W.toAffine.FunctionField
local notation "V" => (W.toAffine⁄F)
local notation "M" => ProductField W

theorem ringHom_ext_factors {L : Type*} [Field L] (f g : M →+* L)
    (h₁ : ∀ a : F, f (first W a) = g (first W a))
    (h₂ : ∀ a : F, f (second W a) = g (second W a)) : f = g := by
  apply EllipticFunction.ringHom_ext V f g h₁
  · exact ((congrArg f (extendFunction_x W (algebraMap K F) rfl)).symm.trans (h₂ (xCoord W))).trans
      (congrArg g (extendFunction_x W (algebraMap K F) rfl))
  · exact ((congrArg f (extendFunction_y W (algebraMap K F) rfl)).symm.trans (h₂ (yCoord W))).trans
      (congrArg g (extendFunction_y W (algebraMap K F) rfl))

section Abstract
variable {C E H : Type*} [Field C] [Field E] [Group H] (i j : C →+* E)
  (determine : ∀ f g : E →+* E, (∀ a, f (i a) = g (i a)) → (∀ a, f (j a) = g (j a)) → f = g)
   (a b : H →* (C ≃+* C)) (t : H → E →+* E)
  (first_map : ∀ σ f, t σ (i f) = i (a σ f))
  (second_map : ∀ σ f, t σ (j f) = j (b σ f))
include a b first_map second_map determine

private theorem product_one : t 1 = RingHom.id E := by
  apply determine
  · intro f
    rw [first_map,map_one]
    rfl
  · intro f
    rw [second_map,map_one]
    rfl

private theorem product_mul (σ τ : H) : t (σ*τ) = (t σ).comp (t τ) := by
  apply determine
  · intro f
    simp only [RingHom.comp_apply,first_map,map_mul]
    rfl
  · intro f
    simp only [RingHom.comp_apply,second_map,map_mul]
    rfl

private def actionOfEmbeddings : H →* (E ≃+* E) where
  toFun σ := RingEquiv.ofRingHom (t σ) (t σ⁻¹)
    ((product_mul i j determine a b t first_map second_map σ σ⁻¹).symm.trans <| (congrArg t (mul_inv_cancel σ)).trans (product_one i j determine a b t first_map second_map))
    ((product_mul i j determine a b t first_map second_map σ⁻¹ σ).symm.trans <| (congrArg t (inv_mul_cancel σ)).trans (product_one i j determine a b t first_map second_map))
  map_one' := RingEquiv.toRingHom_injective (product_one i j determine a b t first_map second_map)
  map_mul' σ τ := RingEquiv.toRingHom_injective (product_mul i j determine a b t first_map second_map σ τ)

end Abstract

variable {G : Type*} [Group G] (a b : G →* (W.toAffine.FunctionField ≃+* W.toAffine.FunctionField))
  (t : G → ProductField W →+* ProductField W)
  (first_map : ∀ σ f, t σ (first W f) = first W (a σ f))
  (second_map : ∀ σ f, t σ (second W f) = second W (b σ f))
include a b first_map second_map

def actionOfFactors : G →* (M ≃+* M) :=
  actionOfEmbeddings (first W) (second W) (ringHom_ext_factors W) a b t first_map second_map

@[simp] theorem actionOfFactors_apply (σ : G) (f : M) : actionOfFactors W a b t first_map second_map σ f = t σ f := rfl

end
end Fpt.PoonenStoll.ProductPullback
