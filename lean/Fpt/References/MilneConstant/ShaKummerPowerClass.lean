import Fpt.References.MilneConstant.ShaKummerHilbert
import Fpt.References.MilneConstant.ShaExtDivisorClasses

/-! Generic Kummer functions with equal geometric character determine the same
unramified power class. Additive families of characters determine additive families
of these classes. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open Fpt.MilneConstant.ShaExt.DivisorClasses

variable {F S U D : Type*} [Field F] [Field S] [Algebra F S] [IsGalois F S]
  [AddCommGroup U] [AddCommGroup D] {m : ℕ} [NeZero m]

/-- A global Kummer function, its root, and the divisor divisibility needed to
define a torsion divisor class. -/
structure KummerFunction (v : Additive Fˣ →+ D) (ξ : S) (χ : Gal(S/F) → ZMod m) where
  function : divisibleDivisor v m
  root : Sˣ
  power : root ^ m = Units.map (algebraMap F S).toMonoidHom function.1.toMul
  action : ∀ σ, σ (root:S) = ξ ^ (χ σ).val * (root:S)

variable {v : Additive Fˣ →+ D} {ξ : S} {χ ψ : Gal(S/F) → ZMod m}

/-- Changing the root or Kummer equation without changing its character multiplies
the rational function by an actual `m`-th power in the base field. -/
theorem KummerFunction.class_eq (f g : KummerFunction v ξ χ) :
    QuotientAddGroup.mk' (ShaExt.DivisorClasses.power v m).range f.function =
      QuotientAddGroup.mk' (ShaExt.DivisorClasses.power v m).range g.function := by
  let t := f.root / g.root
  have fixed (σ : Gal(S/F)) : σ (t:S) = (t:S) := by
    simp only [t, Units.val_div_eq_div_val]
    rw [map_div₀, f.action, g.action]
    have hn : ξ ^ (χ σ).val ≠ 0 := by
      intro he
      have bad := g.action σ
      rw [he, zero_mul] at bad
      exact g.root.ne_zero (σ.injective (bad.trans σ.map_zero.symm))
    exact mul_div_mul_left _ _ hn
  obtain ⟨b, hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fixed
  have hb0 : b ≠ 0 := fun h => t.ne_zero (by simpa [h] using hb.symm)
  let u := Units.mk0 b hb0
  have htu : Units.map (algebraMap F S).toMonoidHom u = t := Units.ext hb
  apply QuotientAddGroup.eq_iff_sub_mem.2
  refine ⟨Additive.ofMul u, Subtype.ext ?_⟩
  change u ^ m = f.function.1.toMul / g.function.1.toMul
  apply Units.map_injective (algebraMap F S).injective
  rw [map_pow, htu, map_div, ← f.power, ← g.power, ← div_pow]

private theorem primitive_pow_add {t : S} (ht : IsPrimitiveRoot t m) (a b : ZMod m) :
    t ^ (a+b).val = t ^ a.val * t ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  exact (congrArg (fun n => t ^ ((a.val + b.val) % n)) ht.eq_orderOf).trans
    (pow_mod_orderOf t _)

def KummerFunction.add (f : KummerFunction v ξ χ) (g : KummerFunction v ξ ψ)
    (hξ : IsPrimitiveRoot ξ m) : KummerFunction v ξ (fun σ => χ σ + ψ σ) where
  function := f.function + g.function
  root := f.root * g.root
  power := by rw [mul_pow, f.power, g.power]; exact (map_mul _ _ _).symm
  action σ := by
    rw [Units.val_mul, map_mul, f.action, g.action, primitive_pow_add hξ]
    ring

private theorem cast_function (h : χ = ψ) (f : KummerFunction v ξ χ) :
    (h ▸ f : KummerFunction v ξ ψ).function = f.function := by
  subst ψ
  rfl

/-- Each additive family of everywhere unramified characters gives a homomorphism
to unramified power classes, independent of all choices of Kummer functions. -/
def geometricPowerClassHom (hξ : IsPrimitiveRoot ξ m) (χ : U →+ (Gal(S/F) → ZMod m))
    (represent : ∀ u, Nonempty (KummerFunction v ξ (χ u))) :
    U →+ (divisibleDivisor v m ⧸ (power v m).range) :=
  let r := fun u => Classical.choice (represent u)
  AddMonoidHom.mk' (fun u => QuotientAddGroup.mk' _ (r u).function) fun u w => by
    let s := (r u).add (r w) hξ
    have eq : χ (u+w) = (fun σ => χ u σ + χ w σ) := χ.map_add u w
    have same := (r (u+w)).class_eq (eq.symm ▸ s)
    exact same.trans (by rw [cast_function]; rfl)

end
end Fpt.MilneConstant.ShaTate
