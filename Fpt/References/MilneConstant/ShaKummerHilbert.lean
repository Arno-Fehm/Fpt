import Fpt.References.MilneTate.LocalHilbertNinety
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Kummer representatives of continuous finite cyclic characters, with chosen generator
and pointwise equality on a separable closure. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open scoped Topology

variable {K S : Type*} [Field K] [Field S] [Algebra K S] [IsGalois K S]
  {m : ℕ} [NeZero m]

private def rootPower (ζ : Kˣ) (hz : IsPrimitiveRoot ζ m) : Multiplicative (ZMod m) →* Kˣ :=
  (Subgroup.zpowers ζ).subtype.comp hz.zmodEquivZPowers.toAddMonoidHom.toMultiplicative

private theorem rootPower_val (ζ : Kˣ) (hz : IsPrimitiveRoot ζ m) (t : Multiplicative (ZMod m)) :
    rootPower ζ hz t = ζ ^ t.toAdd.val := by
  have e := hz.zmodEquivZPowers_apply_coe_nat t.toAdd.val
  rw [ZMod.natCast_zmod_val] at e
  exact congrArg (fun y : Additive (Subgroup.zpowers ζ) => y.toMul.1) e

/-- Every continuous cyclic character is the action on an actual nonzero Kummer
root. Its `m`-th power lies in the original field. -/
theorem exists_scalar_Kummer_root (ζ : Kˣ) (hζ : IsPrimitiveRoot ζ m)
    (χ : Gal(S/K) →ₜ* Multiplicative (ZMod m)) :
    ∃ (x : Sˣ) (a : Kˣ), x^m = Units.map (algebraMap K S).toMonoidHom a ∧
      ∀ σ : Gal(S/K), σ (x:S) = algebraMap K S (ζ:K) ^ (χ σ).toAdd.val * (x:S) := by
  let ψ := (rootPower ζ hζ).comp χ.toMonoidHom
  let c := (Units.map (algebraMap K S).toMonoidHom).comp ψ
  have hc (g h : Gal(S/K)) : (c (g*h):S) = g (c h : S) * (c g : S) := by
    change (c (g*h):S) = g (algebraMap K S ((ψ h):K)) * (c g:S)
    rw [g.commutes, map_mul, Units.val_mul, mul_comm]
    rfl
  have ho : IsOpen {g : Gal(S/K) | c g = 1} :=
    χ.continuous.isOpen_preimage _ (isOpen_discrete {t | Units.map (algebraMap K S).toMonoidHom
      (rootPower ζ hζ t) = 1})
  obtain ⟨x, hx⟩ := MilneTate.continuous_hilbert90 c hc ho
  have char (σ : Gal(S/K)) : σ (x:S) = algebraMap K S (ζ:K) ^ (χ σ).toAdd.val * (x:S) := by
    have h := (div_eq_iff x.ne_zero).1 (hx σ)
    change σ (x:S) = algebraMap K S ((rootPower ζ hζ (χ σ)):K) * (x:S) at h
    simpa only [rootPower_val, Units.val_pow_eq_pow_val, map_pow] using h
  have hζS : (algebraMap K S (ζ:K))^m = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hζ.pow_eq_one, Units.val_one, map_one]
  have fixed (σ : Gal(S/K)) : σ ((x:S)^m) = (x:S)^m := by
    rw [map_pow, char, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, hζS, one_pow, one_mul]
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fixed
  have ha0 : a ≠ 0 := fun h => (pow_ne_zero m x.ne_zero) (by simpa [h] using ha.symm)
  exact ⟨x, Units.mk0 a ha0, Units.ext ha.symm, char⟩

end
end Fpt.MilneConstant.ShaTate
