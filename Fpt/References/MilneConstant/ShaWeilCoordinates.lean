import Fpt.References.MilneConstant.ShaWeilDivisionCharacter
import Fpt.References.MilneConstant.ShaKummerPowerClass

/-! Scalar coordinates of elliptic Kummer characters in a chosen primitive
root. The full set of coordinates detects the torsion point. -/
namespace Fpt.MilneConstant.ShaTate
open WeierstrassCurve TauCeti.Isogeny
noncomputable section
attribute [local instance] Classical.decEq

variable {k : Type*} [Field k] {N : ℕ} [NeZero N] {ζ : kˣ}

def rootIndex (hζ : IsPrimitiveRoot ζ N) : Additive (rootsOfUnity N k) ≃+ ZMod N :=
  (MulEquiv.subgroupCongr hζ.zpowers_eq.symm).toAdditive.trans hζ.zmodEquivZPowers.symm

theorem rootIndex_spec (hζ : IsPrimitiveRoot ζ N) (x : Additive (rootsOfUnity N k)) :
    ζ ^ (rootIndex hζ x).val = (x.toMul : kˣ) := by
  let a := rootIndex hζ x
  let y := (MulEquiv.subgroupCongr hζ.zpowers_eq.symm).toAdditive x
  have eq : hζ.zmodEquivZPowers a = y := hζ.zmodEquivZPowers.apply_symm_apply y
  have val := hζ.zmodEquivZPowers_apply_coe_nat a.val
  rw [ZMod.natCast_zmod_val, eq] at val
  exact (congrArg (fun t : Additive (Subgroup.zpowers ζ) => t.toMul.val) val).symm

variable [DecidableEq k] [IsSepClosed k] (W : WeierstrassCurve k) [W.IsElliptic] (hN : (N:k) ≠ 0)
local notation "V" => Submodule.torsionBy ℤ W.toAffine.Point (N:ℤ)

def weilCoordinate (hζ : IsPrimitiveRoot ζ N) (T : V) : V →+ ZMod N :=
  (rootIndex hζ).toAddMonoidHom.comp ((weilPairing W N hN).flip T)

theorem weilCoordinate_detect (hζ : IsPrimitiveRoot ζ N) {x y : V}
    (same : ∀ T, weilCoordinate W hN hζ T x = weilCoordinate W hN hζ T y) : x = y := by
  apply sub_eq_zero.mp
  apply weilPairing_nondegenerate W N hN
  intro T
  rw [map_sub, AddMonoidHom.sub_apply]
  exact sub_eq_zero.mpr ((rootIndex hζ).injective (same T))

theorem weilCoordinate_spec (hζ : IsPrimitiveRoot ζ N) (x T : V) :
    (ζ:k) ^ (weilCoordinate W hN hζ T x).val = (((weilPairing W N hN x T).toMul : kˣ):k) :=
  congrArg (fun u : kˣ => (u:k)) (rootIndex_spec hζ (weilPairing W N hN x T))

end
end Fpt.MilneConstant.ShaTate
