import Fpt.References.MilneConstant.EllipticCompositionTrace
import Fpt.References.MilneConstant.TraceFiniteReduction
import Fpt.References.MilneConstant.SupersingularTate
import WeilConjectures.GroupTheory.TateModuleQuotient

/-! The integral two-adic trace of an actual endomorphism of the constant curve. -/
namespace Fpt.MilneConstant.TateGraph
open AddCommGroup TauCeti.Isogeny Fpt.CharThree
noncomputable section
set_option quotPrecheck false
variable {K : Type} [Field K] [CharP K 3] [IsSepClosed K]
attribute [local instance] Classical.decEq
local notation "W" => constantModel K
local notation "M" => (W).toAffine.Point
local instance : (W).IsElliptic := shortModel_elliptic one_ne_zero

private def ellipticReduction (n : ℕ) :
    tateModule 2 (M) →ₛₗ[PadicInt.toZModPow (p := 2) n] AddSubgroup.torsionBy (M) ((2^n : ℕ) : ℤ) where
  toFun t := ⟨t.val n, by
    change ((2^n : ℕ) : ℤ) • t.val n = 0
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using tateModule.pow_zsmul_coe t n⟩
  map_add' _ _ := rfl
  map_smul' a t := by
    rw [← tateModule.natCast_appr, Nat.cast_smul_eq_nsmul (ZMod (2^n)) (a.appr n)]
    apply Subtype.ext
    exact (tateModule.coe_smul_apply a t n).trans (natCast_zsmul _ _)

private theorem ellipticReduction_surjective (n : ℕ) :
    Function.Surjective (ellipticReduction (K := K) n) := by
  intro y
  obtain ⟨t,ht⟩ := tateModule.surjective_toTorsionBy (Supersingular.constant_divisible (K := K)) n
    ⟨y.val,by simpa only [Nat.cast_pow,Nat.cast_ofNat] using y.property⟩
  exact ⟨t,Subtype.ext (congrArg Subtype.val ht)⟩

set_option maxHeartbeats 900000 in
/-- Passing the determinant-degree computation at every finite level to the limit. -/
theorem trace_constant_elliptic_tate (f : Hom (W).toAffine (W).toAffine) :
    LinearMap.trace ℤ_[2] (tateModule 2 (M)) (tateModule.map f.pointMapHom) =
      (ellipticCompositionTrace f : ℤ_[2]) := by
  obtain ⟨e⟩ := Supersingular.rank_two (K := K)
  let b := (Pi.basisFun ℤ_[2] (Fin 2)).map e.symm
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff K 3 2).mp h
    omega
  have hn : ((2^n : ℕ) : K) ≠ 0 := by simpa using pow_ne_zero n h2
  obtain ⟨c⟩ := (W).nonempty_basis_torsionBy (2^n) hn
  have compat (x : tateModule 2 (M)) :
      ellipticReduction n (tateModule.map f.pointMapHom x) =
        f.torsionLinearMap (2^n) (ellipticReduction n x) := by
    apply Subtype.ext
    change f.pointMapHom (x.val n) =
      (f.torsionLinearMap (2^n) (ellipticReduction n x)).val
    rw [Hom.torsionLinearMap_apply]
    rfl
  exact (trace_of_finite_reduction b c (ellipticReduction n) (ellipticReduction_surjective n)
    (tateModule.map f.pointMapHom) (f.torsionLinearMap (2^n)) compat).trans
      ((trace_torsionLinearMap (N := 2^n) f hn).trans
        (map_intCast (PadicInt.toZModPow (p := 2) n) (ellipticCompositionTrace f)).symm)

end
end Fpt.MilneConstant.TateGraph
