import Fpt.References.MilneConstant.ShaPicardCoordinates

/-! Automatic integral linearity of the Tate-valued monodromy map. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open AddCommGroup

variable {U A : Type*} [AddCommGroup U] [Module ℤ_[2] U] [AddCommGroup A]

/-- Every additive homomorphism from a dyadic module to a Tate module is
dyadically linear. At level n its scalar action factors through ℤ/2ⁿ. -/
def linearOfAddTate (f : U →+ tateModule 2 A) : U →ₗ[ℤ_[2]] tateModule 2 A where
  toAddHom := f.toAddHom
  map_smul' c u := by
    apply Subtype.ext
    funext n
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n c)
    rw [Nat.cast_ofNat] at hb
    have decomp : c • u = (c.appr n) • u + (2:ℤ)^n • (b • u) := by
      calc
        _ = ((c.appr n : ℤ_[2]) + (2:ℤ_[2])^n * b) • u :=
          congrArg (· • u) (by rw [← hb]; abel)
        _ = _ := by
          rw [add_smul, Nat.cast_smul_eq_nsmul, mul_smul,
            show (2:ℤ_[2])^n = ((2:ℤ)^n : ℤ) by push_cast; rfl, Int.cast_smul_eq_zsmul]
    change (f (c • u)).1 n = (c • f u).1 n
    rw [decomp, map_add, map_nsmul, map_zsmul]
    change (c.appr n) • (f u).1 n + (2:ℤ)^n • (f (b • u)).1 n =
      (c.appr n : ℤ) • (f u).1 n
    have killed : (2:ℤ)^n • (f (b • u)).1 n = 0 := tateModule.pow_zsmul_coe (f (b • u)) n
    rw [killed, add_zero, natCast_zsmul]

end
end Fpt.MilneConstant.ShaTate
