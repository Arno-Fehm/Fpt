import Fpt.References.MilneConstant.TateThetaScalarActions

/-! The ambiguity in a theta section is exactly a character of the subgroup. -/
namespace Fpt.MilneConstant
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open CartesianMonoidalCategory MonObj Scheme.Modules
noncomputable section
universe u
variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A] [IsAbelianVariety A]
variable (H : Subgroup (𝟙_ (Over (Spec (.of k))) ⟶ A)) (L : A.left.Modules) [L.IsInvertible]
variable (s t : H →* ThetaGroup H L) (hs : Function.RightInverse s (thetaProjection H L))
variable (ht : Function.RightInverse t (thetaProjection H L))

private def thetaSectionRatio (x : H) : (thetaProjection H L).ker :=
  ⟨(s x)⁻¹ * t x, by
    change thetaProjection H L ((s x)⁻¹ * t x) = 1
    rw [map_mul, map_inv, hs, ht, inv_mul_cancel]⟩

/-- This character multiplies the first section into the second one. -/
def thetaSectionCharacter : H →* kˣ :=
  (thetaScalarsEquiv H L).symm.toMonoidHom.comp {
    toFun := thetaSectionRatio H L s t hs ht
    map_one' := by apply Subtype.ext; simp [thetaSectionRatio]
    map_mul' := by
      intro x y
      apply Subtype.ext
      have h := thetaKernel_commutes H L (thetaSectionRatio H L s t hs ht x) (s y)⁻¹
      change (s (x*y))⁻¹ * t (x*y) = ((s x)⁻¹ * t x) * ((s y)⁻¹ * t y)
      rw [map_mul, map_mul, mul_inv_rev]
      calc
        ((s y)⁻¹ * (s x)⁻¹) * (t x * t y) =
            ((s y)⁻¹ * ((s x)⁻¹ * t x)) * t y := by simp only [_root_.mul_assoc]
        _ = (((s x)⁻¹ * t x) * (s y)⁻¹) * t y := congrArg (· * t y) h.symm.eq
        _ = _ := _root_.mul_assoc _ _ _ }

theorem thetaSectionCharacter_spec (x : H) :
    s x * (thetaScalarsEquiv H L (thetaSectionCharacter H L s t hs ht x)).val = t x := by
  simp [thetaSectionCharacter, thetaSectionRatio]

theorem thetaSectionCharacter_ratio (x : H) :
    (thetaScalarsEquiv H L (thetaSectionCharacter H L s t hs ht x)).val = (s x)⁻¹ * t x := by
  change ((thetaScalarsEquiv H L) ((thetaScalarsEquiv H L).symm _)).val = _
  rw [MulEquiv.apply_symm_apply]
  rfl

end
end Fpt.MilneConstant
