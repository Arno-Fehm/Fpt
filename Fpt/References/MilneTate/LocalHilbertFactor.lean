import Fpt.References.MilneTate.LocalHilbertCup

/-! A choice of square root replaces the Kummer cup by the usual
quadratic cyclic factor set. This comparison is explicit on cochains. -/
namespace Fpt.MilneTate
open Fpt.PoonenStoll Fpt.PoonenStoll.Connecting Fpt.MilneLocalEuler
noncomputable section
variable {K : Type*} [Field K]
local notation "Ks" => SeparableClosure K
local notation "Gk" => Gal(Ks/K)

/-- If the cup vanishes, its inhomogeneous factor set is a coboundary,
with a locally constant trivializing cochain. -/
theorem cup_coboundary_units {χ ψ : Gk →ₜ* SignGroup} (hz : quadraticCharacterCup K χ ψ = 0) :
    ∃ f : C(Gk,Brauer.Scalars K), ∀ g h : Gk,
      (f g : Additive Ksˣ).toMul * (g • (f h : Additive Ksˣ).toMul) =
        signUnit Ks (Multiplicative.ofAdd ((ψ g).toAdd * (χ h).toAdd)) * (f (g*h) : Additive Ksˣ).toMul := by
  obtain ⟨f,hf⟩ := (QuotientAddGroup.eq_zero_iff _).mp hz
  refine ⟨f,fun g h => ?_⟩
  apply div_eq_iff_eq_mul.mp
  exact congrArg (fun z : twoCocycles Gk (Brauer.Scalars K) => (z.val (g,h) : Additive Ksˣ).toMul) hf

private theorem product_phase (χ ψ : Gk →ₜ* SignGroup) (s b : Ksˣ)
    (hs : s*s = b) (hsign : ∀ g : Gk, g • s = signUnit Ks (ψ g) * s) (g h : Gk) :
    (if χ g = 1 then 1 else s) * (g • (if χ h = 1 then 1 else s)) =
      signUnit Ks (Multiplicative.ofAdd ((ψ g).toAdd * (χ h).toAdd)) *
        (if χ (g*h) = 1 then 1 else s) * (if χ g ≠ 1 ∧ χ h ≠ 1 then b else 1) := by
  rcases sign_cases (χ g) with hg | hg <;> rcases sign_cases (χ h) with hh | hh <;>
    simp only [map_mul,hg,hh,one_mul,mul_one,smul_one,hsign,
      show (1 : SignGroup).toAdd = (0 : ZMod 2) from rfl, mul_zero,
      show (Multiplicative.ofAdd (1 : ZMod 2)).toAdd = 1 from rfl, mul_one,
      show Multiplicative.ofAdd (0 : ZMod 2) = 1 from rfl, map_one,
      show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide,
      show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 by decide,
      ite_true,ite_false,ne_eq,not_true_eq_false,not_false_eq_true,
      and_false,false_and,and_self,true_and] <;> try rfl
  rw [← hs]
  ac_rfl

/-- A trivial cup yields a cochain whose differential equals `b`
exactly when both arguments act nontrivially on the quadratic radical. -/
theorem cyclic_factor_of_cup_zero [NeZero (2:Ks)] (a b : Kˣ)
    (hz : squareClassCup K (QuotientGroup.mk a) (QuotientGroup.mk b) = 0) :
    ∃ (d : Gk → Ksˣ), IsOpen {g : Gk | d g = 1} ∧ ∀ g h : Gk,
      d g * (g • d h) = d (g*h) *
        (if quadraticCharacterMap (S:=Ks) a g ≠ 1 ∧ quadraticCharacterMap (S:=Ks) a h ≠ 1
        then Units.map (algebraMap K Ks).toMonoidHom b else 1) := by
  let χ := quadraticCharacterMap (S:=Ks) a
  let ψ := quadraticCharacterMap (S:=Ks) b
  let B := Units.map (algebraMap K Ks).toMonoidHom b
  obtain ⟨t,ht⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K Ks (b:K)) 2
  have tn : t ≠ 0 := fun h => b.ne_zero ((algebraMap K Ks).injective (by simpa [h] using ht.symm))
  let s := Units.mk0 t tn
  have hsq : s*s=B := Units.ext (by change t*t = algebraMap K Ks (b:K); rw [← pow_two,ht])
  have hs (g : Gk) : g • s = signUnit Ks (ψ g)*s := Units.ext (quadraticCharacterMap_on_root b t ht g)
  obtain ⟨f,hf⟩ := cup_coboundary_units hz
  let c (g : Gk) := (f g : Additive Ksˣ).toMul
  let w (g : Gk) := if χ g = 1 then 1 else s
  let d (g : Gk) := w g / c g
  refine ⟨d, ?_, fun g h => ?_⟩
  · let ph : Gk → Brauer.Scalars K := fun g => Additive.ofMul (w g)
    have hp : Continuous ph :=
      (continuous_of_discreteTopology (f := fun z : SignGroup => (show Brauer.Scalars K from Additive.ofMul
        (if z = 1 then (1:Ksˣ) else s)))).comp χ.continuous
    exact (isOpen_discrete ({0} : Set (Brauer.Scalars K))).preimage (hp.sub f.continuous)
  · change (w g/c g)*(g • (w h/c h)) = (w (g*h)/c (g*h))*_
    rw [smul_div',div_mul_div_comm,product_phase χ ψ s B hsq hs g h,hf g h]
    have cancel (A V F D : Ksˣ) : (A*V*F)/(A*D)=V/D*F := by
      simp only [div_eq_mul_inv,mul_inv_rev]
      calc
        _ = (A*A⁻¹)*(V*D⁻¹*F) := by ac_rfl
        _ = _ := by simp
    exact cancel _ _ _ _

end
end Fpt.MilneTate
