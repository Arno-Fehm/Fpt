import Fpt.References.MilneConstant.ShaKummerCharacterDetection
import Fpt.References.MilneConstant.ShaKummerDividedPic
import Fpt.References.MilneConstant.ShaGeometricRestrictionImage
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure

/-! Equality of the geometric Picard coordinates detects equality of the
original two-power monodromy on the entire geometric Galois subgroup. -/
namespace Fpt.MilneConstant.ShaTate
open Fpt.CharThree Fpt.EllipticGalois FunctionField
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
attribute [local instance] Classical.decEq

private theorem product_dual_separates {V : Type*} [AddCommGroup V] {m : ℕ}
    (e : V ≃+ ZMod m × ZMod m) {a b : V} (h : ∀ φ : V →+ ZMod m, φ a = φ b) : a = b :=
  e.injective (Prod.ext (h ((AddMonoidHom.fst _ _).comp e.toAddMonoidHom))
    (h ((AddMonoidHom.snd _ _).comp e.toAddMonoidHom)))

variable {k κ D : Type} [Field k] [Field D] [Field κ] [IsAlgClosed κ]
  [Algebra k (SeparableClosure D)] (C : Scheme.{0}) [C.Over (Spec (.of κ))]
  [IsIntegral C] [IsNoetherian C] [IsCurve (C ↘ Spec (.of κ))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of κ))] [IsProper (C ↘ Spec (.of κ))]
local notation "F" => C.functionField
local notation "Ω" => SeparableClosure F
local notation "Δ" => geometricConstantExtension k D (SeparableClosure D)

theorem geometric_picard_coordinates_detect {V : Type} [AddCommGroup V]
    (m : ℕ) [NeZero m] [NeZero (m : κ)] (basis : V ≃+ ZMod m × ZMod m)
    (ζ : F) (primitive : IsPrimitiveRoot ζ m) (e : (Δ) ≃+* F)
    (x y : (Δ).fixingSubgroup → V)
    (f : ∀ φ : V →+ ZMod m, KummerFunction C.div (algebraMap F Ω ζ)
      (fun σ => φ (x ⟨(geometricCurveMap e.toRingHom).res σ, geometricCurveMap_res_mem e.toRingHom σ⟩)))
    (g : ∀ φ : V →+ ZMod m, KummerFunction C.div (algebraMap F Ω ζ)
      (fun σ => φ (y ⟨(geometricCurveMap e.toRingHom).res σ, geometricCurveMap_res_mem e.toRingHom σ⟩))) :
    (∀ φ, ShaExt.geometricUnramifiedPowersEquivPic (K:=κ) C m (NeZero.ne _)
        (QuotientAddGroup.mk' _ (f φ).function) =
      ShaExt.geometricUnramifiedPowersEquivPic (K:=κ) C m (NeZero.ne _)
        (QuotientAddGroup.mk' _ (g φ).function)) ↔ x = y := by
  let equiv := ShaExt.geometricUnramifiedPowersEquivPic (K:=κ) C m (NeZero.ne _)
  constructor
  · intro equal
    funext h
    have mem : h.val ∈ (geometricCurveMap e.toRingHom).res.toMonoidHom.range :=
      (geometricCurveMap_res_image e).symm ▸ h.property
    obtain ⟨σ, hσ⟩ := mem
    apply product_dual_separates basis
    intro φ
    have same := ((f φ).class_eq_iff primitive (g φ)).mp (equiv.injective (equal φ))
    have arg : (⟨(geometricCurveMap e.toRingHom).res σ, geometricCurveMap_res_mem e.toRingHom σ⟩ :
      (Δ).fixingSubgroup) = h := Subtype.ext hσ
    exact (by simpa only [arg] using congrFun same σ)
  · rintro rfl φ
    exact congrArg equiv ((f φ).class_eq (g φ))

end
end Fpt.MilneConstant.ShaTate
