import Fpt.References.MilneConstant.ShaKummerPowerClass
import Fpt.References.MilneConstant.ShaKummerDividedPic

/-! Transition of geometric Picard classes attached to compatible characters,
even when their Kummer equations are chosen independently. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open Fpt.MilneConstant.ShaExt.DivisorClasses

variable {F S D : Type*} [Field F] [Field S] [Algebra F S] [IsGalois F S]
  [AddCommGroup D] {v : Additive Fˣ →+ D} {m d : ℕ} [NeZero m] [NeZero (m*d)]
  {ξ : S} {χ : Gal(S/F) → ZMod (m*d)} {ψ : Gal(S/F) → ZMod m}

/-- Take the `d`-th power of a root at level `md`. Its Kummer function stays
the same, and its character reduces modulo `m`. -/
def KummerFunction.lower (f : KummerFunction v ξ χ) (hξ : IsPrimitiveRoot (ξ^d) m)
    (reduce : ∀ σ, ψ σ = ((χ σ).val : ZMod m)) : KummerFunction v (ξ^d) ψ where
  function := ⟨f.function.1, by
    obtain ⟨D,hd⟩ := (mem_divisibleDivisor v (m*d) f.function.1).1 f.function.2
    exact (mem_divisibleDivisor v m _).2 ⟨d • D, (mul_smul m d D).symm.trans hd⟩⟩
  root := f.root^d
  power := by rw [← pow_mul, Nat.mul_comm d m, f.power]
  action σ := by
    simp only [Units.val_pow_eq_pow_val, map_pow, f.action, mul_pow]
    congr 1
    rw [reduce, ZMod.val_natCast, ← pow_mul, Nat.mul_comm _ d, pow_mul]
    calc
      _ = (ξ^d)^((χ σ).val % orderOf (ξ^d)) := (pow_mod_orderOf _ _).symm
      _ = _ := congrArg (fun n => (ξ^d)^((χ σ).val % n)) hξ.eq_orderOf.symm

variable {κ : Type} [Field κ] [IsAlgClosed κ] (C : Scheme.{0}) [C.Over (Spec (.of κ))]
  [IsIntegral C] [IsNoetherian C] [IsCurve (C ↘ Spec (.of κ))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of κ))] [IsProper (C ↘ Spec (.of κ))]

/-- Compatible scalar characters give compatible torsion points of the geometric
Picard group regardless of the Kummer functions used at their two levels. -/
theorem compatible_Kummer_picard_classes {m d : ℕ} [NeZero m] [NeZero (m*d)]
    (hm : (m:κ) ≠ 0) (hmd : ((m*d:ℕ):κ) ≠ 0)
    {ξ : SeparableClosure C.functionField} (hξ : IsPrimitiveRoot (ξ^d) m)
    {χ : Gal(SeparableClosure C.functionField/C.functionField) → ZMod (m*d)}
    {ψ : Gal(SeparableClosure C.functionField/C.functionField) → ZMod m}
    (reduce : ∀ σ, ψ σ = ((χ σ).val : ZMod m))
    (f : KummerFunction C.div ξ χ) (g : KummerFunction C.div (ξ^d) ψ) :
    d • (ShaExt.geometricUnramifiedPowersEquivPic C (m*d) hmd (QuotientAddGroup.mk' _ f.function)).1 =
      (ShaExt.geometricUnramifiedPowersEquivPic C m hm (QuotientAddGroup.mk' _ g.function)).1 := by
  let t := f.lower hξ reduce
  rw [← t.class_eq g]
  exact ShaExt.geometricKummerPic_transition C m d hm hmd f.function t.function rfl

end
end Fpt.MilneConstant.ShaTate
