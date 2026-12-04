import Fpt.References.PoonenStoll.ProductAction

/-! Pullback on the product field along a semilinear automorphism in the
first factor and a translated semilinear automorphism in the second.
Both projections recover their prescribed maps. -/

namespace Fpt.PoonenStoll.ProductPullback
open WeierstrassCurve WeierstrassCurve.Affine EllipticFunction
open scoped WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 850000
variable {K : Type*} [Field K] (W : WeierstrassCurve K)
local notation "F" => W.toAffine.FunctionField
local notation "V" => (W.toAffine⁄F)
local notation "M" => ProductField W
variable (σ : K ≃+* K) (hσ : W.map σ.toRingHom = W)
  (τ : W.toAffine.FunctionField ≃+* W.toAffine.FunctionField)
  (hτ : ∀ a : K, τ (algebraMap K W.toAffine.FunctionField a) = algebraMap K W.toAffine.FunctionField (σ a))
include σ hσ τ hτ

theorem productModel_stable : (V).map τ.toRingHom = V := by
  change (W.map (algebraMap K F)).map τ.toRingHom = W.map (algebraMap K F)
  have eq : τ.toRingHom.comp (algebraMap K F) = (algebraMap K F).comp σ.toRingHom := RingHom.ext hτ
  rw [WeierstrassCurve.map_map, eq, ← WeierstrassCurve.map_map, hσ]

def coefficientLift : M →+* M := extendFunction V τ.toRingHom (productModel_stable W σ hσ τ hτ)

theorem coefficientLift_first (f : F) : coefficientLift W σ hσ τ hτ (first W f) = first W (τ f) :=
  extendFunction_constant V _ _ f

theorem coefficientLift_second (f : F) :
    coefficientLift W σ hσ τ hτ (second W f) = second W (extendFunction W σ.toRingHom hσ f) := by
  let m := coefficientLift W σ hσ τ hτ
  let e := productModel_stable W σ hσ τ hτ
  have h : m.comp (second W) = (second W).comp (extendFunction W σ.toRingHom hσ) := by
    apply EllipticFunction.ringHom_ext W
    · intro a
      change m (second W (algebraMap K F a)) = second W (extendFunction W σ.toRingHom hσ (algebraMap K F a))
      rw [second_constant,extendFunction_constant,second_constant]
      exact (coefficientLift_first W σ hσ τ hτ _).trans (congrArg (first W) (hτ a))
    · exact (congrArg m (extendFunction_x W (algebraMap K F) rfl)).trans
        ((extendFunction_x V τ.toRingHom e).trans ((extendFunction_x W (algebraMap K F) rfl).symm.trans
          (congrArg (second W) (extendFunction_x W σ.toRingHom hσ).symm)))
    · exact (congrArg m (extendFunction_y W (algebraMap K F) rfl)).trans
        ((extendFunction_y V τ.toRingHom e).trans ((extendFunction_y W (algebraMap K F) rfl).symm.trans
          (congrArg (second W) (extendFunction_y W σ.toRingHom hσ).symm)))
  exact DFunLike.congr_fun h f

variable [W.IsElliptic]

def translatedLift (Q : W.toAffine.Point) : M →+* M :=
  (moveSecond W Q).toRingHom.comp (coefficientLift W σ hσ τ hτ)

theorem translatedLift_first (Q : W.toAffine.Point) (f : F) :
    translatedLift W σ hσ τ hτ Q (first W f) = first W (τ f) :=
  (congrArg (moveSecond W Q) (coefficientLift_first W σ hσ τ hτ f)).trans (moveSecond_first W Q _)

theorem translatedLift_second (Q : W.toAffine.Point) (f : F) :
    translatedLift W σ hσ τ hτ Q (second W f) = second W (translateFunction W Q (extendFunction W σ.toRingHom hσ f)) :=
  (congrArg (moveSecond W Q) (coefficientLift_second W σ hσ τ hτ f)).trans (moveSecond_second W Q _)

end
end Fpt.PoonenStoll.ProductPullback
