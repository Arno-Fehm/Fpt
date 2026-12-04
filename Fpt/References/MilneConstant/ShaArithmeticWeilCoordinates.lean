import Fpt.References.MilneConstant.ShaWeilArithmeticPoints
import Fpt.References.MilneConstant.ShaPicardCoordinates

/-! The finite arithmetic torsion groups used by the Sha tower are
canonically identified with the elliptic torsion over geometric constants;
the identification commutes with the transition maps. -/
namespace Fpt.MilneConstant.ShaTate
open Fpt.CharThree Fpt.EllipticGalois FunctionField WeierstrassCurve
open scoped WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq

variable {k D κ F : Type} [Field k] [Field D] [Field κ] [IsSepClosed κ] [CharP κ 3] [Field F]
  [Algebra k (SeparableClosure D)] [Algebra κ F] [Algebra κ (SeparableClosure F)]
  [IsScalarTower κ F (SeparableClosure F)]
local instance : (constantModel κ).IsElliptic := shortModel_elliptic one_ne_zero
local notation "A" => GeometricPoints (constantModel D)
local notation "W" => constantModel κ
local notation "Ω" => SeparableClosure F
local notation "Δ" => geometricConstantExtension k D (SeparableClosure D)

def torsionIndexCongr {M : Type*} [AddCommGroup M] {m n : ℤ} (h : m = n) :
    Submodule.torsionBy ℤ M m ≃+ Submodule.torsionBy ℤ M n where
  toFun x := ⟨x.val,h ▸ x.property⟩
  invFun x := ⟨x.val,h.symm ▸ x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private theorem dyadicLevel_nonzero (n : ℕ) : ((2^n:ℕ):κ) ≠ 0 := by
  push_cast
  exact pow_ne_zero n (by have h := (CharP.cast_eq_zero_iff κ 3 2); norm_num at h ⊢; aesop)

def arithmeticTorsionOverConstants (e : (Δ) ≃+* F) (n : ℕ) :
    JacobianTate.torsion A n ≃+ Submodule.torsionBy ℤ (W).toAffine.Point (2^n:ℤ) := by
  let g := geometricPointsOverConstants (κ:=κ) e
  have hcast : ((2^n:ℕ):ℤ) = (2^n:ℤ) := by norm_cast
  let b := torsionBaseChangeEquiv (B:=Ω) W (2^n) (dyadicLevel_nonzero n)
  exact (AddEquiv.torsionByCongr g (2^n:ℤ)).trans ((torsionIndexCongr hcast.symm).trans
    (b.symm.trans (torsionIndexCongr hcast)))

theorem arithmeticTorsionOverConstants_spec (e : (Δ) ≃+* F) (n : ℕ) (x : JacobianTate.torsion A n) :
    extendConstantPoint W Ω ((arithmeticTorsionOverConstants (κ:=κ) e n x).val) =
      geometricPointsOverConstants (κ:=κ) e x.val := by
  let b := torsionBaseChangeEquiv (B:=Ω) W (2^n) (dyadicLevel_nonzero n)
  let y : Submodule.torsionBy ℤ ((W)⁄Ω).toAffine.Point ((2^n:ℕ):ℤ) :=
    ⟨geometricPointsOverConstants (κ:=κ) e x.val,by
      change ((2^n:ℕ):ℤ) • (geometricPointsOverConstants (κ:=κ) e x.val) = 0
      rw [← map_zsmul]
      simp [show (2:ℤ)^n • x.val = 0 from x.property]⟩
  exact congrArg Subtype.val (b.apply_symm_apply y)

theorem arithmeticTorsionOverConstants_double (e : (Δ) ≃+* F) (n : ℕ)
    (x : JacobianTate.torsion A (n+1)) :
    (arithmeticTorsionOverConstants (κ:=κ) e n (doubleTorsion n x)).val =
      (2:ℤ) • (arithmeticTorsionOverConstants (κ:=κ) e (n+1) x).val := by
  apply (extendConstantPoint_injective (B:=Ω) W)
  rw [map_zsmul, arithmeticTorsionOverConstants_spec, arithmeticTorsionOverConstants_spec]
  exact map_zsmul (geometricPointsOverConstants (κ:=κ) e) 2 x.val

end
end Fpt.MilneConstant.ShaTate
