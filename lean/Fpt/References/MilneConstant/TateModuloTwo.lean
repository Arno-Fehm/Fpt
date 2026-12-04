import WeilConjectures.GroupTheory.TateModuleQuotient
import Mathlib.RingTheory.Nakayama
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-! A group of algebraic homomorphisms which realizes all maps on the first
torsion level spans all integral Tate-module maps. The source and target can
be different, as in the Jacobian-to-elliptic realization problem. -/
namespace Fpt.MilneConstant.Supersingular
open AddCommGroup
open scoped Pointwise
noncomputable section
variable {J E : Type*} [AddCommGroup J] [AddCommGroup E]
local notation "R" => ℤ_[2]
private abbrev T (A : Type*) [AddCommGroup A] := tateModule 2 A
private abbrev B (A : Type*) [AddCommGroup A] := AddSubgroup.torsionBy A ((2:ℤ)^1)
private abbrev twice (A : Type*) [AddCommGroup A] : Submodule R (T A) := (2:R)^1 • ⊤

private theorem mem_twice {A : Type*} [AddCommGroup A] (x : T A) :
    x ∈ twice A ↔ ∃ y : T A, (2:R) • y = x := by
  simp only [twice, pow_one, Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]

private def quotientMap (u : T J →ₗ[R] T E) : (T J ⧸ twice J) →ₗ[R] (T E ⧸ twice E) :=
  (twice J).mapQ (twice E) u (by
    intro x hx
    obtain ⟨y,rfl⟩ := (mem_twice x).mp hx
    exact (mem_twice _).mpr ⟨u y,(u.map_smul _ _).symm⟩)

private def reduce (jdiv : ∀ x : J, ∃ y, (2:ℤ) • y = x) (ediv : ∀ x : E, ∃ y, (2:ℤ) • y = x)
    (u : T J →ₗ[R] T E) : B J →+ E :=
  (B E).subtype.comp ((tateModule.quotientAddEquivTorsionBy 2 E ediv 1).toAddMonoidHom.comp
    ((quotientMap u).toAddMonoidHom.comp (tateModule.quotientAddEquivTorsionBy 2 J jdiv 1).symm.toAddMonoidHom))

private theorem reduce_coord (jdiv : ∀ x : J, ∃ y, (2:ℤ) • y = x) (ediv : ∀ x : E, ∃ y, (2:ℤ) • y = x)
    (u : T J →ₗ[R] T E) (t : T J) : reduce jdiv ediv u (tateModule.toTorsionBy 2 J 1 t) = (u t).1 1 := by
  let e := tateModule.quotientAddEquivTorsionBy 2 J jdiv 1
  change ((tateModule.quotientAddEquivTorsionBy 2 E ediv 1) ((quotientMap u) (e.symm (e (Submodule.Quotient.mk t))))).1 = _
  rw [e.symm_apply_apply]; rfl

private theorem divide_map [Module.Free R (T J)] (v : T J →ₗ[R] T E)
    (half : ∀ t, ∃ s, (2:R) • s = v t) : ∃ w : T J →ₗ[R] T E, (2:R) • w = v := by
  classical
  let basis := Module.Free.chooseBasis R (T J)
  choose d hd using fun i => half (basis i)
  refine ⟨basis.constr R d, basis.ext fun i => ?_⟩
  simpa only [LinearMap.smul_apply, Module.Basis.constr_basis] using hd i

/-- Surjectivity on geometric two-torsion implies integral spanning of
Tate-module homomorphisms, by Nakayama's lemma. -/
theorem tate_span_of_realizes_two [Module.Free R (T J)] [Module.Finite R (T J →ₗ[R] T E)]
    (jdiv : ∀ x : J, ∃ y, (2:ℤ) • y = x) (ediv : ∀ x : E, ∃ y, (2:ℤ) • y = x)
    (H : AddSubgroup (J →+ E))
    (realize : ∀ f : B J →+ E, ∃ g ∈ H, ∀ x : B J, g x.1 = f x) :
    Submodule.span R (tateModule.map (ℓ:=2) '' (H : Set (J →+ E))) = ⊤ := by
  let S := Submodule.span R (tateModule.map (ℓ:=2) '' (H : Set (J →+ E)))
  let I := Ideal.span ({(2:R)} : Set R)
  have radical : I ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top, PadicInt.maximalIdeal_eq_span_p]
    exact le_rfl
  apply top_unique
  apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top radical
  intro u _
  obtain ⟨g,hg,ag⟩ := realize (reduce jdiv ediv u)
  let v := u - tateModule.map g
  have hv : ∀ t, ∃ s, (2:R) • s = v t := by
    intro t
    apply (mem_twice _).mp
    have h : v t ∈ (tateModule.toTorsionBy 2 E 1).ker := by
      apply AddMonoidHom.mem_ker.mpr
      apply Subtype.ext
      change (u t).1 1 - g (t.1 1) = 0
      exact sub_eq_zero.mpr ((reduce_coord jdiv ediv u t).symm.trans (ag (tateModule.toTorsionBy 2 J 1 t)).symm)
    rw [tateModule.ker_toTorsionBy] at h
    exact h
  obtain ⟨w,hw⟩ := divide_map v hv
  have gw : u = tateModule.map g + (2:R) • w := by rw [hw]; exact (add_sub_cancel _ _).symm
  rw [gw]
  have hg' : tateModule.map (ℓ := 2) g ∈ S := Submodule.subset_span ⟨g,hg,rfl⟩
  apply Submodule.add_mem_sup hg'
  rw [Submodule.ideal_span_singleton_smul]
  exact Submodule.smul_mem_pointwise_smul _ _ _ trivial

end
end Fpt.MilneConstant.Supersingular
