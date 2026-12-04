import Fpt.References.MilneConstant.TateCyclicVector
import Mathlib.NumberTheory.Padics.RingHoms

/-! For an odd power of the characteristic-three Frobenius, its square
is a nonsquare scalar in the two-adic integers. This determines its
commutant when there is a commuting cyclic operator. -/
namespace Fpt.MilneConstant.Supersingular
noncomputable section
local notation "R" => ℤ_[2]

theorem odd_neg_three_not_square (h : ℕ) (odd : Odd h) (a : R) : a^2 ≠ (-3:R)^h := by
  intro e
  have mod8 := congrArg (PadicInt.toZModPow (p:=2) 3) e
  obtain ⟨m,hm⟩ := odd
  have hm' : h=2*m+1 := by omega
  have val : (-3:ZMod 8)^h = -3 := by
    rw [hm',pow_succ,pow_mul,show (-3:ZMod 8)^2=1 by decide,one_pow,one_mul]
  simp only [map_pow,map_neg,map_ofNat] at mod8
  have no : ∀ t : ZMod 8, t^2 ≠ -3 := by decide
  exact no _ (mod8.trans val)

variable {V : Type*} [AddCommGroup V] [Module R V]

/-- An operator with nonsquare scalar square cannot itself be a scalar. -/
theorem nonscalar_odd_frobenius (e : V ≃ₗ[R] (Fin 2 → R)) (F : V →ₗ[R] V)
    {h : ℕ} (odd : Odd h) (sq : ∀ x, F (F x) = (-3:R)^h • x) (a : R) :
    F ≠ a • LinearMap.id := by
  intro eq
  let t := e.symm (fun _ => 1)
  have et : e t = fun _ => 1 := e.apply_symm_apply _
  have z := congrArg (fun x => e x 0) (sq t)
  rw [eq] at z
  apply odd_neg_three_not_square h odd a
  simpa [et,pow_two,smul_smul] using z

/-- Any map commuting with Frobenius lies in the span of the identity and
the cyclic operator. -/
theorem odd_frobenius_centralizer (e : V ≃ₗ[R] (Fin 2 → R)) (s F f : V →ₗ[R] V)
    (v : V) (span : Submodule.span R {v,s v}=⊤)
    (equiv_s : ∀ x, F (s x)= s (F x)) (equiv_f : ∀ x, f (F x)=F (f x))
    {h : ℕ} (odd : Odd h) (sq : ∀ x, F (F x) = (-3:R)^h • x) :
    ∃ a b : R, f=a • LinearMap.id+b • s := by
  obtain ⟨a,b,eq⟩ := centralizer_cyclic_pair s F v span equiv_s
  have hb : b ≠ 0 := by
    intro hz
    apply nonscalar_odd_frobenius e F odd sq a
    simpa [hz] using eq
  apply centralizer_cyclic_pair s f v span
  intro x
  have he := equiv_f x
  rw [eq] at he
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul] at he
  have cancel : b • f (s x)=b • s (f x) := add_left_cancel he
  apply e.injective
  funext i
  apply mul_left_cancel₀ hb
  simpa using congrArg (fun z => e z i) cancel

end
end Fpt.MilneConstant.Supersingular
