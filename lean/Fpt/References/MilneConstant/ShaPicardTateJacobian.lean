import Fpt.References.MilneConstant.ShaExtKummerGalois
import WeilConjectures.GroupTheory.TateModule

/-! Passing from the geometric Picard Tate module to the Tate module of
the geometric points of the degree-zero Picard scheme. -/
namespace Fpt.MilneConstant.ShaExt
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj AlgebraicGeometry AddCommGroup

variable {B : Type*} [CommGroup B] (d : B →* Multiplicative ℤ)

/-- Every Tate coordinate has integer degree zero. -/
theorem tate_coord_degree_zero (t : tateModule 2 (Additive B)) (n : ℕ) :
    d (t.1 n).toMul = 1 := by
  have h := congrArg d.toAdditive (tateModule.pow_zsmul_coe t n)
  rw [map_zsmul, map_zero] at h
  change d.toAdditive (t.1 n) = 0
  exact (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by decide : (2:ℤ) ≠ 0))

/-- The inclusion of the degree-zero Picard subgroup induces an isomorphism
on integral Tate modules. Its inverse preserves every actual coordinate. -/
def tateDegreeZero : tateModule 2 (Additive B) ≃ₗ[ℤ_[2]] tateModule 2 (Additive d.ker) where
  toFun t := ⟨fun n => Additive.ofMul ⟨(t.1 n).toMul,tate_coord_degree_zero d t n⟩,
    fun n => (show Function.Injective d.ker.subtype.toAdditive from Subtype.val_injective)
      (by rw [map_zsmul, map_zero]; exact tateModule.pow_zsmul_coe t n),
    fun n => (show Function.Injective d.ker.subtype.toAdditive from Subtype.val_injective)
      (by rw [map_zsmul]; exact tateModule.zsmul_coe_succ t n)⟩
  invFun := tateModule.map d.ker.subtype.toAdditive
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c t := by
    apply Subtype.ext
    funext n
    apply Subtype.ext
    rfl

universe u
variable {K : Type u} [Field K] [IsAlgClosed K] (C : Scheme.{u}) [C.Over (Spec (.of K))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))] [IsProper (C ↘ Spec (.of K))]

/-- The integral comparison applies both to the Jacobian on the geometric curve
and to a Jacobian descended to a finite field of constants. -/
def geometricPicardTateEquiv {P : Type*} [CommGroup P] (e : picardZero K C ≃* P) :
    tateModule 2 (Additive C.Pic) ≃ₗ[ℤ_[2]] tateModule 2 (Additive P) :=
  (tateDegreeZero (Scheme.picDegreeHom K C)).trans (tateModule.congr e.toAdditive)

omit [IsAlgClosed K] in
/-- Coordinate formula for the integral comparison. -/
theorem geometricPicardTateEquiv_coord {P : Type*} [CommGroup P] (e : picardZero K C ≃* P)
    (t : tateModule 2 (Additive C.Pic)) (n : ℕ) :
    ((geometricPicardTateEquiv C e t).1 n).toMul =
      e ⟨(t.1 n).toMul, tate_coord_degree_zero (Scheme.picDegreeHom K C) t n⟩ := rfl

end
end Fpt.MilneConstant.ShaExt
