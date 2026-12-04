import Fpt.References.MilneConstant.ShaKummerPowerClass

/-! Changing the generator of the roots of unity and the corresponding scalar
coordinate in an arithmetic Kummer equation. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
variable {F S D : Type*} [Field F] [Field S] [Algebra F S] [IsGalois F S]
  [AddCommGroup D] {v : Additive Fˣ →+ D} {m : ℕ} [NeZero m]
  {ξ : S} {χ ψ : Gal(S/F) → ZMod m}

private theorem pow_val_mul (hξ : IsPrimitiveRoot ξ m) (c : ℕ) (u : ZMod m) :
    (ξ^c)^u.val = ξ^(((c:ZMod m)*u).val) := by
  have h : ((c*u.val:ℕ):ZMod m) = (c:ZMod m)*u := by rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [← h, ZMod.val_natCast, ← pow_mul]
  exact (pow_mod_orderOf ξ _).symm.trans (congrArg (fun n => ξ ^ ((c*u.val) % n)) hξ.eq_orderOf.symm)

/-- Reading a Kummer equation with respect to the original primitive root
instead of its `c`-th power multiplies the character by `c`. -/
def KummerFunction.changeGenerator (hξ : IsPrimitiveRoot ξ m) (c : ℕ)
    {η : S} (gen : η = ξ^c) (f : KummerFunction v η χ) (eq : ∀ σ, (c:ZMod m)*χ σ = ψ σ) :
    KummerFunction v ξ ψ where
  function := f.function
  root := f.root
  power := f.power
  action σ := by
    rw [f.action σ]
    apply congrArg (fun x : S => x * (f.root : S))
    rw [gen, pow_val_mul hξ, eq]

omit [NeZero m] in
/-- If Frobenius acts by the integer `r` on torsion, and by `r²` on roots of
unity, the arithmetic conjugate character expressed in the original root
of unity is `r` times the original character. -/
theorem cyclotomic_scalar_conjugation {A : Type*} [AddCommGroup A] (r : ℤ)
    (φ : A →+ ZMod m) (x y : A) (xy : r • y = x) :
    ((r*r).toNat : ZMod m)*φ y = (r • φ) x := by
  subst x
  rw [AddMonoidHom.zsmul_apply, map_zsmul]
  simp only [zsmul_eq_mul]
  have h : (↑(r*r).toNat : ℤ) = r*r := Int.toNat_of_nonneg (mul_self_nonneg r)
  rw [← Int.cast_natCast, h, Int.cast_mul, mul_assoc]

end
end Fpt.MilneConstant.ShaTate
