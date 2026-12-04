import Fpt.References.MilneConstant.ShaKummerCharacterDetection
import Fpt.References.MilneConstant.ShaKummerDividedPic

/-! The geometric Picard construction is an injective homomorphism
on the entire group of scalar characters represented by unramified powers.
This permits comparison of linear combinations of geometric maps. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open Fpt.MilneConstant.ShaExt Fpt.MilneConstant.ShaExt.DivisorClasses
noncomputable section

variable {F S D : Type*} [Field F] [Field S] [Algebra F S] [IsGalois F S]
    [AddCommGroup D] (v : Additive Fˣ →+ D) {n : ℕ} [NeZero n] {ζ : F}

def unramifiedCharacters (prim : IsPrimitiveRoot ζ n) : AddSubgroup (Gal(S/F) → ZMod n) where
  carrier := {χ | Nonempty (KummerFunction v (algebraMap F S ζ) χ)}
  zero_mem' := ⟨{
    function := 0
    root := 1
    power := by simp
    action := fun σ => by simp }⟩
  add_mem' := fun ⟨f⟩ ⟨g⟩ => ⟨f.add g (prim.map_of_injective (algebraMap F S).injective)⟩
  neg_mem' := by
    rintro χ ⟨f⟩
    let ξ := algebraMap F S ζ
    have hξ := prim.map_of_injective (algebraMap F S).injective
    have negpow (a : ZMod n) : ξ ^ (-a).val = (ξ^a.val)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add, ← pow_mod_orderOf, ← hξ.eq_orderOf, ← ZMod.val_add, neg_add_cancel, ZMod.val_zero, pow_zero]
    exact ⟨{
      function := -f.function
      root := f.root⁻¹
      power := by rw [inv_pow, f.power]; exact (map_inv _ _).symm
      action := fun σ => by
        simp only [Units.val_inv_eq_inv_val, Pi.neg_apply]
        change σ ((f.root:S)⁻¹) = ξ ^ (-(χ σ)).val * (f.root:S)⁻¹
        rw [map_inv₀, f.action, negpow, mul_inv] }⟩

def unramifiedCharacterPowerClass (prim : IsPrimitiveRoot ζ n) :
    unramifiedCharacters (S:=S) v prim →+ (divisibleDivisor v n ⧸ (power v n).range) :=
  geometricPowerClassHom (prim.map_of_injective (algebraMap F S).injective)
    (unramifiedCharacters (S:=S) v prim).subtype fun χ => χ.property

theorem unramifiedCharacterPowerClass_spec (prim : IsPrimitiveRoot ζ n)
    (χ : unramifiedCharacters (S:=S) v prim) (f : KummerFunction v (algebraMap F S ζ) χ.val) :
    unramifiedCharacterPowerClass v prim χ = QuotientAddGroup.mk' _ f.function :=
  (Classical.choice χ.property).class_eq f

theorem unramifiedCharacterPowerClass_injective (prim : IsPrimitiveRoot ζ n) :
    Function.Injective (unramifiedCharacterPowerClass (S:=S) v prim) := by
  intro χ ψ h
  apply Subtype.ext
  let f := Classical.choice χ.property
  let g := Classical.choice ψ.property
  exact ((f.class_eq_iff prim g).mp h)

variable {κ : Type} [Field κ] [IsAlgClosed κ] (C : Scheme.{0}) [C.Over (Spec (.of κ))]
    [IsIntegral C] [IsNoetherian C] [IsCurve (C ↘ Spec (.of κ))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of κ))] [IsProper (C ↘ Spec (.of κ))]

def unramifiedCharacterPicard (hn : (n:κ) ≠ 0) {ξ : C.functionField} (prim : IsPrimitiveRoot ξ n) :
    unramifiedCharacters (S:=SeparableClosure C.functionField) C.div prim →+
      AddSubgroup.torsionBy (Additive C.Pic) (n:ℤ) :=
  (geometricUnramifiedPowersEquivPic (K:=κ) C n hn).toAddMonoidHom.comp
    (unramifiedCharacterPowerClass C.div prim)

theorem unramifiedCharacterPicard_injective (hn : (n:κ) ≠ 0) {ξ : C.functionField} (prim : IsPrimitiveRoot ξ n) :
    Function.Injective (unramifiedCharacterPicard C hn prim) :=
  (geometricUnramifiedPowersEquivPic (K:=κ) C n hn).injective.comp (unramifiedCharacterPowerClass_injective C.div prim)

end
end Fpt.MilneConstant.ShaTate
