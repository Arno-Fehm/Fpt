import Fpt.References.MilneTate.Definitions
import Fpt.References.MilneTate.KummerIndexAll
import Fpt.References.MilneLocalEuler.LocalOrder
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness

/-! Every local Kummer subspace has half the dimension of cohomology.
Consequently, for a perfect local pairing, isotropy is sufficient for
the Kummer subspace to be its own annihilator. -/
namespace Fpt.MilneTate
open Fpt.MilneDuality Fpt.CompletedPlace Module
noncomputable section
section Linear
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

private theorem half_of_card_square (W : Submodule (ZMod 2) V) (h : Nat.card V = Nat.card W^2) :
    finrank (ZMod 2) W + finrank (ZMod 2) W = finrank (ZMod 2) V := by
  rw [Module.natCard_eq_pow_finrank (K:=ZMod 2) (V:=V),
    Module.natCard_eq_pow_finrank (K:=ZMod 2) (V:=W),sq,←pow_add] at h
  apply Nat.pow_right_injective (by decide : 1 < 2)
  simpa using h.symm

private theorem orthogonal_of_half (W : Submodule (ZMod 2) V)
    (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (perfect : Function.Bijective B)
    (iso : ∀ x ∈ W, ∀ z ∈ W, B x z = 0)
    (dim : finrank (ZMod 2) W + finrank (ZMod 2) W = finrank (ZMod 2) V) :
    ∀ y, (∀ z∈W, B y z=0) ↔ y∈W := by
  let f : V →ₗ[ZMod 2] Module.Dual (ZMod 2) W := W.dualRestrict.comp B
  have sur : Function.Surjective f := Subspace.dualRestrict_surjective.comp perfect.surjective
  have inc : W ≤ f.ker := fun x hx => LinearMap.ext (fun z => iso x hx z.val z.property)
  have e := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Subspace.dual_finrank_eq] at e
  have eqn : W = f.ker := Submodule.eq_of_le_of_finrank_le inc (by omega)
  intro y
  constructor
  · intro a
    rw [eqn]
    exact LinearMap.ext (fun z => a z.val z.property)
  · exact iso y

/-- A finite isotropic subspace of square-root order is its own annihilator. -/
theorem orthogonal_of_card_square (W : Submodule (ZMod 2) V)
    (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) (perfect : Function.Bijective B)
    (iso : ∀ x ∈ W, ∀ z ∈ W, B x z = 0) (size : Nat.card V = Nat.card W ^ 2) :
    ∀ y, (∀ z ∈ W, B y z = 0) ↔ y ∈ W :=
  orthogonal_of_half W B perfect iso (half_of_card_square W size)

end Linear
variable {k : Type} [Field k] [CharP k 3] [Finite k]

theorem kummer_half_dimension (p : Place k) (E : WeierstrassCurve (FieldAt p)) [E.IsElliptic] :
    finrank (ZMod 2) (curveKummer E) + finrank (ZMod 2) (curveKummer E) =
      finrank (ZMod 2) (curveH E) := by
  have size := Fpt.MilneLocalEuler.elliptic_localH_card p E
  let : Finite (curveH E) := size.1
  have h : Nat.card (curveH E) = Nat.card (curveKummer E)^2 :=
    size.2.trans (congrArg (fun n : ℕ => n^2) (elliptic_localKummer_card p E).symm)
  exact half_of_card_square (curveKummer E) h

theorem fieldOrthogonal_of_kummer_isotropic (p : Place k)
    (B : ∀ E : WeierstrassCurve (FieldAt p), TatePairing E) (perfect : FieldPerfect B)
    (iso : ∀ (E : WeierstrassCurve (FieldAt p)), E.IsElliptic →
      ∀ x ∈ curveKummer E, ∀ z ∈ curveKummer E, B E x z = 0) : FieldOrthogonal B := by
  intro E he
  let : E.IsElliptic := he
  let : Finite (curveH E) := (Fpt.MilneLocalEuler.elliptic_localH_card p E).1
  exact orthogonal_of_half (curveKummer E) (B E) (perfect E he) (iso E he) (kummer_half_dimension p E)

end
end Fpt.MilneTate
