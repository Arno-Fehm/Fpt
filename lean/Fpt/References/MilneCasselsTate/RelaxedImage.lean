import Fpt.References.MilneCasselsTate.LocalTateHalving
import Mathlib.GroupTheory.Coset.Card

/-! Single-place witnesses give independent Kummer cosets over a finite set
when the ordinary Selmer group localizes to zero on that set. -/
namespace Fpt.Selmer
noncomputable section
attribute [local instance] Classical.decEq

variable {I C : Type*} [AddCommGroup C] [Module (ZMod 2) C]
    {H : I → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module (ZMod 2) (H i)]
    (loc : ∀ i, C →ₗ[ZMod 2] H i) (W : ∀ i, Submodule (ZMod 2) (H i))

/-- Localizations at one place of classes satisfying the conditions everywhere else. -/
def onePlaceImage (i : I) : Submodule (ZMod 2) (H i) :=
  (group loc (fun j => if j = i then ⊤ else W j)).map (loc i)

theorem mem_onePlaceImage {i : I} {u : H i} :
    u ∈ onePlaceImage loc W i ↔ ∃ x : C, (∀ j ≠ i, loc j x ∈ W j) ∧ loc i x = u := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, fun j hj => by simpa [hj] using mem_group.mp hx j, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, mem_group.mpr fun j => by by_cases hj : j = i <;> simp [hj, hx], rfl⟩

/-- If the ordinary Selmer group fills the local condition at one place,
reciprocity identifies the single-place relaxed image with that local condition. -/
theorem onePlaceImage_eq_of_onto {B : ∀ i, H i →ₗ[ZMod 2] H i →ₗ[ZMod 2] ZMod 2}
    (recip : Reciprocity loc B)
    (lag : ∀ i y, (∀ z ∈ W i, B i y z = 0) ↔ y ∈ W i) {i : I}
    (onto : W i ≤ (group loc W).map (loc i)) : onePlaceImage loc W i = W i := by
  apply le_antisymm
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := (mem_onePlaceImage loc W).mp hu
    apply (lag i _).mp
    intro z hz
    obtain ⟨y, hy, rfl⟩ := onto hz
    exact recip.at_one i x y fun j hj => (lag j _).mpr (hx j hj) _ (mem_group.mp hy j)
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := onto hu
    exact (mem_onePlaceImage loc W).mpr ⟨x, fun j _ => mem_group.mp hx j, rfl⟩

variable [∀ i, Finite (H i)]

private theorem card_localQuotient (i : I)
    (kummer : Nat.card (H i) = Nat.card (W i) ^ 2) :
    Nat.card (H i ⧸ W i) = Nat.card (W i) := by
  apply Nat.mul_right_cancel (Nat.card_pos (α := W i))
  calc
    Nat.card (H i ⧸ W i) * Nat.card (W i) = Nat.card (H i) :=
      (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (W i).toAddSubgroup).symm
    _ = Nat.card (W i) * Nat.card (W i) := by rw [kummer, pow_two]

/-- A singleton relaxed class gives every local Kummer coset if its image
has square-root order and ordinary Selmer localizations vanish at the place. -/
theorem onePlaceQuotient_surjective (i : I)
    (zero : ∀ x ∈ group loc W, loc i x = 0)
    (singleton : Nat.card (H i) = Nat.card (onePlaceImage loc W i) ^ 2)
    (kummer : Nat.card (H i) = Nat.card (W i) ^ 2) :
    Function.Surjective ((W i).mkQ.domRestrict (onePlaceImage loc W i)) := by
  let : Finite (H i ⧸ W i) := Finite.of_surjective _ (W i).mkQ_surjective
  let f := (W i).mkQ.domRestrict (onePlaceImage loc W i)
  apply ((Nat.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩).surjective
  · apply (injective_iff_map_eq_zero f).mpr
    intro u hu
    obtain ⟨x, hx, hxi⟩ := (mem_onePlaceImage loc W).mp u.property
    have hwi : loc i x ∈ W i := by
      rw [hxi]
      exact (Submodule.Quotient.mk_eq_zero _).mp hu
    have hx' : x ∈ group loc W := mem_group.mpr fun j => by
      by_cases hj : j = i
      · subst j
        exact hwi
      · exact hx j hj
    exact Subtype.ext (hxi.symm.trans (zero x hx'))
  · rw [card_localQuotient W i kummer]
    exact (Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0)) (singleton.symm.trans kummer)

/-- Reduction modulo the Kummer conditions is an isomorphism on the relaxed
image when each singleton gives every Kummer coset and ordinary Selmer
localizations vanish on the chosen set. -/
def relaxedImageQuotientEquiv (S : Finset I)
    (zero : ∀ i ∈ S, ∀ x ∈ group loc W, loc i x = 0)
    (singleton : ∀ i ∈ S, Nat.card (H i) = Nat.card (onePlaceImage loc W i) ^ 2)
    (kummer : ∀ i ∈ S, Nat.card (H i) = Nat.card (W i) ^ 2) :
    relaxedImage loc W S ≃ₗ[ZMod 2] (∀ i : S, H i ⧸ W i) := by
  let f : relaxedImage loc W S →ₗ[ZMod 2] (∀ i : S, H i ⧸ W i) :=
    (LinearMap.pi fun i : S => (W i).mkQ.comp (LinearMap.proj i)).domRestrict _
  apply LinearEquiv.ofBijective f
  constructor
  · apply (injective_iff_map_eq_zero f).mpr
    intro u hu
    obtain ⟨x, hx, hu'⟩ := (mem_relaxedImage loc W S).mp u.property
    have hx' : x ∈ group loc W := mem_group.mpr fun i => by
      by_cases hi : i ∈ S
      · have h := congrFun hu (⟨i, hi⟩ : S)
        change (W i).mkQ (u.val ⟨i, hi⟩) = 0 at h
        rw [← congrFun hu' (⟨i, hi⟩ : S)] at h
        exact (Submodule.Quotient.mk_eq_zero _).mp h
      · exact hx i hi
    apply Subtype.ext
    exact hu'.symm.trans (funext fun i => zero i i.property x hx')
  · intro b
    have lift (i : S) : ∃ x : C, (∀ j ≠ (i : I), loc j x ∈ W j) ∧
        (W i).mkQ (loc i x) = b i := by
      obtain ⟨u, hu⟩ := onePlaceQuotient_surjective loc W i (zero i i.property)
        (singleton i i.property) (kummer i i.property) (b i)
      obtain ⟨x, hx, hxi⟩ := (mem_onePlaceImage loc W).mp u.property
      exact ⟨x, hx, (congrArg (W i).mkQ hxi).trans hu⟩
    obtain ⟨y, hy⟩ := Classical.axiomOfChoice lift
    let x := ∑ i : S, y i
    refine ⟨⟨fun i => loc i x, (mem_relaxedImage loc W S).mpr ⟨x, ?_, rfl⟩⟩, ?_⟩
    · intro j hj
      rw [map_sum]
      exact (W j).sum_mem fun i _ => (hy i).1 j fun eq => hj (eq ▸ i.property)
    · funext i
      change ((W i).mkQ.comp (loc i)) x = b i
      rw [show x = ∑ j : S, y j from rfl, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · exact (hy i).2
      · intro j _ hji
        exact (Submodule.Quotient.mk_eq_zero _).mpr
          ((hy j).1 i (Subtype.val_injective.ne hji).symm)

/-- The square-root order on a finite set follows from the singleton orders
when every ordinary Selmer class has zero localization throughout the set. -/
theorem relaxedImage_card_square (S : Finset I)
    (zero : ∀ i ∈ S, ∀ x ∈ group loc W, loc i x = 0)
    (singleton : ∀ i ∈ S, Nat.card (H i) = Nat.card (onePlaceImage loc W i) ^ 2)
    (kummer : ∀ i ∈ S, Nat.card (H i) = Nat.card (W i) ^ 2) :
    Nat.card (∀ i : S, H i) = Nat.card (relaxedImage loc W S) ^ 2 := by
  rw [Nat.card_congr (relaxedImageQuotientEquiv loc W S zero singleton kummer).toEquiv,
    Nat.card_pi, Nat.card_pi, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ =>
    (kummer i i.property).trans (congrArg (· ^ 2) (card_localQuotient W i (kummer i i.property)).symm)

end
end Fpt.Selmer

namespace Fpt.MilneDuality
open Fpt.CharThree Fpt.CompletedPlace Fpt.EllipticGalois Fpt.Kummer
noncomputable section
attribute [local instance] Classical.decEq
variable {k : Type} [Field k] [CharP k 3] [Finite k] (a b : RatFunc k)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

/-- For a Selmer group of order two, the singleton orders suffice on any
finite set where the generator localizes to zero. -/
theorem relaxedImage_card_square_of_generator_zero (ha : a ≠ 0) (S : Finset (Place k))
    (rank : Nat.card (selmerGroup a b ha) = 2) (t : selmerGroup a b ha) (ht : t ≠ 0)
    (zero : ∀ p ∈ S, localization a b p t.val = 0)
    (singleton : ∀ p ∈ S, Nat.card (localH a b p) =
      Nat.card (Selmer.onePlaceImage (localization a b) (localKummer a b) p) ^ 2) :
    Nat.card (∀ p : S, localH a b p) =
      Nat.card (Selmer.relaxedImage (localization a b) (localKummer a b) S) ^ 2 := by
  let : (shortModel a b).IsElliptic := shortModel_elliptic ha
  let (p : Place k) : Finite (localH a b p) :=
    (MilneLocalEuler.elliptic_localH_card p ((shortModel a b).map (inclusion p))).1
  refine Selmer.relaxedImage_card_square (localization a b) (localKummer a b) S ?_ singleton ?_
  · intro p hp x hx
    rw [selmer_eq a b ha, AddSubgroup.mem_toZModSubmodule] at hx
    let u : selmerGroup a b ha := ⟨x, hx⟩
    obtain ⟨v, _, exhaustive⟩ := (Nat.card_eq_two_iff' (0 : selmerGroup a b ha)).mp rank
    change localization a b p u.val = 0
    by_cases hu : u = 0
    · rw [hu]
      exact map_zero _
    · rw [(exhaustive u hu).trans (exhaustive t ht).symm]
      exact zero p hp
  · intro p _
    let E := (shortModel a b).map (inclusion p)
    exact (MilneLocalEuler.elliptic_localH_card p E).2.trans
      (congrArg (· ^ 2) (MilneTate.elliptic_localKummer_card p E).symm)

end
end Fpt.MilneDuality
