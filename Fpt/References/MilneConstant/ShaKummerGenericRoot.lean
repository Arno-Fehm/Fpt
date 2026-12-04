import Fpt.References.MilneConstant.ShaLocalMapMonodromy
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Generic Kummer characters on the base change to algebraically closed constants. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField Polynomial
attribute [local instance] Classical.decEq

/-- Two roots of the same Kummer function give the same character if the chosen
primitive root of unity belongs to the base field. -/
theorem root_character_unique {K S : Type*} [Field K] [Field S] [Algebra K S]
    {m : ℕ} [NeZero m] {ζ : K} (hζ : IsPrimitiveRoot ζ m) {x y : S}
    (hx : x ≠ 0) (hy : y ≠ 0) (xy : x^m = y^m) (σ : Gal(S/K)) (u v : ZMod m)
    (ex : σ x = (algebraMap K S ζ) ^ u.val * x)
    (ey : σ y = (algebraMap K S ζ) ^ v.val * y) : u = v := by
  have hζS := hζ.map_of_injective (algebraMap K S).injective
  have hz : (x/y)^m = 1 := by rw [div_pow, xy, div_self (pow_ne_zero _ hy)]
  obtain ⟨i, _, hi⟩ := hζS.eq_pow_of_pow_eq_one hz
  have fixed : σ (x/y) = x/y := by rw [← hi, map_pow, σ.commutes]
  have ratio : (algebraMap K S ζ)^u.val = (algebraMap K S ζ)^v.val := by
    rw [map_div₀, ex, ey, div_eq_div_iff (mul_ne_zero (pow_ne_zero _ (hζS.ne_zero (NeZero.ne m))) hy) hy] at fixed
    exact mul_right_cancel₀ (mul_ne_zero hx hy) (by simpa only [mul_assoc, mul_comm, mul_left_comm] using fixed)
  exact ZMod.val_injective m (hζS.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ratio)

variable {k κ D L : Type} [Field k] [CharP k 3] [Finite k] [Field κ] [IsAlgClosed κ]
  [Field D] [Field L] [Algebra k (SeparableClosure D)] [Algebra k (SeparableClosure L)]

/-- All automorphisms of a geometric function field's separable closure fix the
algebraic constants from any finite field embedded in that closure. -/
theorem fixes_all_constants_of_geometric_field (j : κ →+* L)
    (σ : Galois L) (c : SeparableClosure L) (hc : c ∈ separableClosure k (SeparableClosure L)) : σ c = c := by
  obtain ⟨d, hd⟩ := finite_frobenius_period hc
  let i := (algebraMap L (SeparableClosure L)).comp j
  let P : κ[X] := X ^ (3 ^ (d:ℕ)) - X
  have h : (P.map i).IsRoot c := by simp [P, Polynomial.IsRoot, hd]
  obtain ⟨b, hb⟩ := (IsAlgClosed.splits P).mem_range_of_isRoot
    (FiniteField.X_pow_card_pow_sub_X_ne_zero κ d.ne_zero (by decide : 1 < 3)) h
  rw [← hb]
  exact σ.commutes (j b)

/-- The generic Galois group after adjoining algebraically closed constants lands
in the original geometric Galois subgroup, on the actual prolongation. -/
theorem generic_restriction_mem_geometric (j : κ →+* L)
    {W : WeierstrassCurve D} {V : WeierstrassCurve L} (f : LocalMap W V) (σ : Galois L) :
    f.res σ ∈ (geometricConstantExtension k D (SeparableClosure D)).fixingSubgroup := by
  apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy => exact f.lift.injective ((f.intertwines σ y).trans
      (fixes_all_constants_of_geometric_field (k:=k) j σ (f.lift y) (map_separable_constant f.lift hy)))
  | algebraMap y => exact (f.res σ).commutes y
  | add _ _ _ _ e e' => rw [map_add, e, e']
  | inv _ _ e => rw [map_inv₀, e]
  | mul _ _ _ _ e e' => rw [map_mul, e, e']

end
end Fpt.MilneConstant.ShaTate
