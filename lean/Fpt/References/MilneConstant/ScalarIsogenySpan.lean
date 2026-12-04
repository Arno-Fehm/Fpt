import Fpt.References.MilneConstant.ShaSupersingularTargets
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! A one-way isogeny from a finite power of the supersingular elliptic curve
suffices for the integral dyadic span, uniformly in the source Tate map. -/
namespace Fpt.MilneConstant.Supersingular
open Fpt.CharThree AddCommGroup
noncomputable section

private theorem finite_kernel_reverse {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (q : A →+ B) (surj : Function.Surjective q) [Finite q.ker] :
    ∃ a : B →+ A, ∀ b, q (a b) = Nat.card q.ker • b := by
  let d := Nat.card q.ker
  let e := QuotientAddGroup.quotientKerEquivOfSurjective q surj
  let v : A ⧸ q.ker →+ A := QuotientAddGroup.lift q.ker (d • AddMonoidHom.id A) (by
    intro x hx
    exact congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨x,hx⟩ : q.ker))))
  refine ⟨v.comp e.symm.toAddMonoidHom,fun b => ?_⟩
  obtain ⟨x,rfl⟩ := surj b
  have eq : e.symm (q x) = QuotientAddGroup.mk' q.ker x := e.symm_apply_eq.mpr rfl
  change q (v (e.symm (q x))) = _
  rw [eq]
  exact map_nsmul q d x

variable {K : Type} [Field K] [CharP K 3] [IsSepClosed K]
variable {J B : Type*} [AddCommGroup J] [AddCommGroup B]
attribute [local instance] Classical.decEq
local notation "R" => ℤ_[2]
local notation "T" => tateModule 2

/-- Only geometric point maps of the elliptic factors and their composites
with coordinate endomorphisms need to be identified with curve pullbacks.
Surjectivity and finite kernel of their sum give a uniform denominator. -/
theorem integral_span_of_elliptic_isogeny {ι : Type*} [Fintype ι]
    (b : ι → E K →+ B) (q : (ι → E K) →+ B) (hq : ∀ x, q x = ∑ l, b l (x l))
    (surj : Function.Surjective q) [Finite q.ker] (j : B →+ J)
    (i : Kˣ) (hi : (i:K)^2 = -1) (S : Submodule R (T (E K) →ₗ[R] T J))
    (contains : ∀ l g, g ∈ coordinateRingOfEndomorphisms i hi →
      tateModule.map (ℓ:=2) ((j.comp (b l)).comp g) ∈ S)
    (U : T (E K) →ₗ[R] T B) :
    (Nat.card q.ker : R) • (tateModule.map j).comp U ∈ S := by
  obtain ⟨a,ha⟩ := finite_kernel_reverse q surj
  let coeff (l : ι) := ((tateModule.map ((Pi.evalAddMonoidHom _ l).comp a)).comp U)
  let summand (l : ι) := (tateModule.map (j.comp (b l))).comp (coeff l)
  have eq : (Nat.card q.ker : R) • (tateModule.map j).comp U = ∑ l, summand l := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.smul_apply,LinearMap.sum_apply, Nat.cast_smul_eq_nsmul]
    apply Subtype.ext
    funext n
    change Nat.card q.ker • j ((U x).1 n) = _
    have val := congrArg j ((ha ((U x).1 n)).symm.trans (hq _))
    rw [map_nsmul,map_sum] at val
    exact val.trans (by simp [summand,coeff,tateModule.map,Finset.sum_apply])
  rw [eq]
  exact Submodule.sum_mem _ (fun l _ =>
    postcompose_tate_endomorphism_mem (j.comp (b l)) i hi S (contains l) _)

end
end Fpt.MilneConstant.Supersingular

