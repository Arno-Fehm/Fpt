import Fpt.References.MilneConstant.ShaKummerPowerClass
import Fpt.References.MilneConstant.ShaKummerGenericRoot

/-! Equality of unramified power classes is detected by their actual generic
characters. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open Fpt.MilneConstant.ShaExt.DivisorClasses
variable {F S D : Type*} [Field F] [Field S] [Algebra F S] [IsGalois F S]
  [AddCommGroup D] {v : Additive Fˣ →+ D} {m : ℕ} [NeZero m]
  {ζ : F} {χ ψ : Gal(S/F) → ZMod m}

/-- The two Kummer characters agree exactly when the quotient of their functions
is a power in the function field. -/
theorem KummerFunction.class_eq_iff (hζ : IsPrimitiveRoot ζ m)
    (f : KummerFunction v (algebraMap F S ζ) χ)
    (g : KummerFunction v (algebraMap F S ζ) ψ) :
    QuotientAddGroup.mk' (ShaExt.DivisorClasses.power v m).range f.function =
      QuotientAddGroup.mk' (ShaExt.DivisorClasses.power v m).range g.function ↔ χ = ψ := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := QuotientAddGroup.eq_iff_sub_mem.1 h
    have p : b.toMul^m = f.function.1.toMul / g.function.1.toMul := congrArg Subtype.val hb
    let c := Units.map (algebraMap F S).toMonoidHom b.toMul
    have power_eq : f.root^m = (g.root*c)^m := by
      rw [mul_pow, f.power, g.power]
      change _ = _ * (Units.map (algebraMap F S).toMonoidHom b.toMul)^m
      rw [← map_pow, p, map_div]
      simp [div_eq_mul_inv, mul_comm, mul_left_comm]
    funext σ
    apply root_character_unique hζ f.root.ne_zero (g.root*c).ne_zero
      (congrArg (fun u : Sˣ => (u:S)) power_eq) σ _ _ (f.action σ)
    change σ ((g.root:S) * algebraMap F S (b.toMul:F)) =
      (algebraMap F S ζ) ^ (ψ σ).val * ((g.root:S) * algebraMap F S (b.toMul:F))
    rw [map_mul, g.action, σ.commutes, mul_assoc]
  · rintro rfl
    exact f.class_eq g

end
end Fpt.MilneConstant.ShaTate
