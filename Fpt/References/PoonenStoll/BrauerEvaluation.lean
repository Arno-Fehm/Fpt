module

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker

/-! The invariant sum in the homogeneous-space definition of the
Cassels–Tate pairing (Poonen–Stoll §3.1, Milne I, Remark 6.11).
The global sequence is Br(K) → H²(Kˢ(X)ˣ) → H²(Kˢ(X)ˣ/Kˢˣ).
The finite family of local Brauer lifts lies in a dependent direct sum.
Only injectivity of the local constant maps and reciprocity on global
constants enter independence of the lifts. -/

@[expose] public section
namespace Fpt.PoonenStoll

open scoped DirectSum
attribute [local instance] Classical.decEq

/-- Data in the two rows of the Brauer diagram for a locally soluble
torsor. The first three groups are global constants, rational functions
and rational functions modulo constants, all in degree two. -/
structure BrauerDiagram (C F P : Type*) [AddCommGroup C] [AddCommGroup F] [AddCommGroup P]
    {V : Type*} (Cv Fv : V → Type*) [∀ v, AddCommGroup (Cv v)] [∀ v, AddCommGroup (Fv v)]
    (D : Type*) [AddCommGroup D] where
  constant : C →+ F
  principal : F →+ P
  exact_global : constant.range = principal.ker
  restrictConstant : C →+ ⨁ v, Cv v
  restrictFunction : ∀ v, F →+ Fv v
  localConstant : ∀ v, Cv v →+ Fv v
  local_injective : ∀ v, Function.Injective (localConstant v)
  commutes : ∀ a v, localConstant v (restrictConstant a v) = restrictFunction v (constant a)
  invariant : ∀ v, Cv v →+ D
  reciprocity : ∀ a, DirectSum.toAddMonoid invariant (restrictConstant a) = 0

namespace BrauerDiagram

variable {C F P V D : Type*} [AddCommGroup C] [AddCommGroup F] [AddCommGroup P]
  {Cv Fv : V → Type*} [∀ v, AddCommGroup (Cv v)] [∀ v, AddCommGroup (Fv v)]
  [AddCommGroup D] (d : BrauerDiagram C F P Cv Fv D)

/-- The two lifts used to compute the value on a principal-function class. -/
def IsLift (x : P) (f : F) (c : ⨁ v, Cv v) : Prop :=
  d.principal f = x ∧ ∀ v, d.localConstant v (c v) = d.restrictFunction v f

theorem isLift_zero : d.IsLift 0 0 0 :=
  ⟨map_zero _, fun v => by simp⟩

theorem IsLift.add {x y : P} {f g : F} {c e : ⨁ v, Cv v}
    (hx : d.IsLift x f c) (hy : d.IsLift y g e) : d.IsLift (x+y) (f+g) (c+e) := by
  refine ⟨by rw [map_add, hx.1, hy.1], fun v => ?_⟩
  change d.localConstant v (c v + e v) = d.restrictFunction v (f+g)
  rw [map_add, map_add, hx.2, hy.2]

theorem IsLift.neg {x : P} {f : F} {c : ⨁ v, Cv v}
    (hx : d.IsLift x f c) : d.IsLift (-x) (-f) (-c) := by
  refine ⟨by rw [map_neg, hx.1], fun v => ?_⟩
  change d.localConstant v (-c v) = d.restrictFunction v (-f)
  rw [map_neg, map_neg, hx.2]

/-- Principal-function classes admitting both the global lift and finite
local Brauer lifts. Arithmetic exactness can give these lifts for a
specific collection of classes. -/
def domain : AddSubgroup P where
  carrier := {x | ∃ f c, d.IsLift x f c}
  zero_mem' := ⟨0, 0, d.isLift_zero⟩
  add_mem' := by
    rintro x y ⟨f, c, hx⟩ ⟨g, e, hy⟩
    exact ⟨f+g, c+e, hx.add d hy⟩
  neg_mem' := by
    rintro x ⟨f, c, hx⟩
    exact ⟨-f, -c, hx.neg d⟩

/-- A global lift belongs to the domain if all of its localizations
come from constants and only finitely many localizations are nonzero.
The local constants can then be assembled into the required direct sum. -/
theorem mem_domain_of_local_lifts (f : F)
    (local_lifts : ∀ v, d.restrictFunction v f ∈ (d.localConstant v).range)
    (finite_support : {v | d.restrictFunction v f ≠ 0}.Finite) :
    d.principal f ∈ d.domain := by
  let s := finite_support.toFinset
  let c := DirectSum.mk Cv s (fun v => (local_lifts v.val).choose)
  refine ⟨f, c, rfl, fun v => ?_⟩
  by_cases hv : v ∈ s
  · rw [show c v = (local_lifts v).choose from DirectSum.mk_apply_of_mem hv]
    exact (local_lifts v).choose_spec
  · have zero : d.restrictFunction v f = 0 := by
      by_contra hn
      exact hv (finite_support.mem_toFinset.mpr hn)
    rw [show c v = 0 from DirectSum.mk_apply_of_notMem hv, map_zero, zero]

/-- Changing either lift changes the finite local family by the restrictions
of one global constant, whose local invariants sum to zero. -/
theorem sum_eq_of_lifts {x : P} {f g : F} {c e : ⨁ v, Cv v}
    (hx : d.IsLift x f c) (hy : d.IsLift x g e) :
    DirectSum.toAddMonoid d.invariant c = DirectSum.toAddMonoid d.invariant e := by
  have hfg : f-g ∈ d.principal.ker := by
    change d.principal (f-g) = 0
    rw [map_sub, hx.1, hy.1, sub_self]
  rw [← d.exact_global] at hfg
  obtain ⟨a, ha⟩ := hfg
  have hce : c-e = d.restrictConstant a := by
    ext v
    apply d.local_injective v
    change d.localConstant v (c v - e v) = _
    rw [map_sub, hx.2, hy.2, ← map_sub, d.commutes, ha]
  apply sub_eq_zero.mp
  rw [← map_sub, hce, d.reciprocity]

/-- The snake homomorphism, followed by the sum of local invariants. -/
noncomputable def evaluation : d.domain →+ D := by
  let value (x : d.domain) := DirectSum.toAddMonoid d.invariant x.property.choose_spec.choose
  have val_eq (x : d.domain) {f : F} {c : ⨁ v, Cv v} (h : d.IsLift x.val f c) :
      value x = DirectSum.toAddMonoid d.invariant c :=
    d.sum_eq_of_lifts x.property.choose_spec.choose_spec h
  refine ⟨⟨value, (val_eq 0 d.isLift_zero).trans (map_zero _)⟩, ?_⟩
  intro x y
  obtain ⟨f, c, hx⟩ := x.property
  obtain ⟨g, e, hy⟩ := y.property
  change value (x+y) = value x + value y
  rw [val_eq (x+y) (hx.add d hy), map_add, val_eq x hx, val_eq y hy]

/-- For every pair of compatible lifts, evaluation is the finite sum of
the local invariants. This formula does not depend on either choice. -/
theorem evaluation_eq_of_lift (x : d.domain) {f : F} {c : ⨁ v, Cv v}
    (h : d.IsLift x.val f c) :
    d.evaluation x = DirectSum.toAddMonoid d.invariant c :=
  d.sum_eq_of_lifts x.property.choose_spec.choose_spec h

/-- In the diagonal calculation, a zero principal-function class
therefore has zero invariant sum even when represented by nonzero lifts. -/
theorem sum_eq_zero_of_lift_zero {f : F} {c : ⨁ v, Cv v}
    (h : d.IsLift 0 f c) : DirectSum.toAddMonoid d.invariant c = 0 :=
  (d.sum_eq_of_lifts h d.isLift_zero).trans (map_zero _)

end BrauerDiagram
end Fpt.PoonenStoll
