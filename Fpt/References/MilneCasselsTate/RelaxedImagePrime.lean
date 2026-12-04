import Fpt.References.MilneCasselsTate.RelaxedImage
import Fpt.Section03.CharThree.PairPrimeDescent

/-! The singleton order at the active and inactive primes of one-prime surgery. -/
namespace Fpt.Selmer
noncomputable section

variable {I C D : Type*} [AddCommGroup C] [Module (ZMod 2) C]
    [AddCommGroup D] [Module (ZMod 2) D]
    {H J : I → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module (ZMod 2) (H i)]
    [∀ i, AddCommGroup (J i)] [∀ i, Module (ZMod 2) (J i)]
    (l : ∀ i, C →ₗ[ZMod 2] H i) (l' : ∀ i, D →ₗ[ZMod 2] J i)
    (W : ∀ i, Submodule (ZMod 2) (H i)) (W' : ∀ i, Submodule (ZMod 2) (J i))

/-- Local conditions at the relaxed place do not enter the transported image. -/
theorem onePlaceImage_map_eq (e : C ≃ₗ[ZMod 2] D) (ev : ∀ i, H i ≃ₗ[ZMod 2] J i)
    (comm : ∀ j x, l' j (e x) = ev j (l j x)) (i : I)
    (away : ∀ j ≠ i, pullConditions ev W' j = W j) :
    (onePlaceImage l W i).map (ev i).toLinearMap = onePlaceImage l' W' i := by
  have localMem (x : C) (j : I) (hj : j ≠ i) : l' j (e x) ∈ W' j ↔ l j x ∈ W j := by
    rw [comm, ← away j hj]
    rfl
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (mem_onePlaceImage l W).mp hu
    exact (mem_onePlaceImage l' W').mpr ⟨e x, fun j hj => (localMem x j hj).mpr (hx j hj), comm i x⟩
  · intro hv
    obtain ⟨y, hy, rfl⟩ := (mem_onePlaceImage l' W').mp hv
    let x := e.symm y
    have eq : e x = y := e.apply_symm_apply y
    refine ⟨l i x, (mem_onePlaceImage l W).mpr ⟨x, fun j hj => (localMem x j hj).mp ?_, rfl⟩, ?_⟩
    · rw [eq]
      exact hy j hj
    · change ev i (l i x) = l' i y
      rw [← comm, eq]

/-- When local cohomology vanishes, its singleton image has square-root order. -/
theorem onePlaceImage_card_square_of_subsingleton (i : I) [Subsingleton (H i)] :
    Nat.card (H i) = Nat.card (onePlaceImage l W i) ^ 2 := by
  let : Unique (H i) := uniqueOfSubsingleton 0
  let : Unique (onePlaceImage l W i) := uniqueOfSubsingleton 0
  simp

/-- A transverse change at one place preserves the relaxed image and makes
the ordinary Selmer localizations vanish at the changed place. -/
theorem onePlaceImage_card_square_after_surgery
    (e : C ≃ₗ[ZMod 2] D) (ev : ∀ i, H i ≃ₗ[ZMod 2] J i)
    (comm : ∀ j x, l' j (e x) = ev j (l j x))
    {B : ∀ i, H i →ₗ[ZMod 2] H i →ₗ[ZMod 2] ZMod 2}
    (recip : Reciprocity l B)
    (lag : ∀ j y, (∀ z ∈ W j, B j y z = 0) ↔ y ∈ W j)
    (i : I) (away : ∀ j ≠ i, pullConditions ev W' j = W j)
    (transverse : Disjoint (W i) (pullConditions ev W' i))
    (onto : W i ≤ (group l W).map (l i))
    (order : Nat.card (H i) = Nat.card (W i) ^ 2) :
    Nat.card (J i) = Nat.card (onePlaceImage l' W' i) ^ 2 ∧
      ∀ x ∈ group l' W', l' i x = 0 := by
  have old := onePlaceImage_eq_of_onto l W recip lag onto
  have eq := onePlaceImage_map_eq l l' W W' e ev comm i away
  refine ⟨?_, ?_⟩
  · rw [← Nat.card_congr (ev i).toEquiv,
      ← Nat.card_congr ((ev i).ofSubmodules _ _ eq).toEquiv, old]
    exact order
  · intro x hx
    obtain ⟨y, rfl⟩ := e.surjective x
    have hy := (transported_mem l l' e ev comm W' y).mp hx
    rw [surgery recip away lag transverse onto] at hy
    exact (comm i y).trans ((congrArg (ev i) hy.2).trans (map_zero _))

end
end Fpt.Selmer

namespace Fpt.CharThree
open Fpt.CompletedPlace Fpt.MilneDuality
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 150000
variable {k : Type} [Field k] [CharP k 3]
local notation "F" => RatFunc k

/-- At the active prime the old Kummer line transports to the new relaxed
image. After surgery, every ordinary Selmer class localizes to zero there. -/
theorem PrimeChange.active_singleton_order [Finite k] {A t s : Bool → F}
    {h : ∀ i, MarkedSelmerClass (A i) (t i)} {i : Bool} {v : Place k}
    {b : selmerGroup ((t i)^2*A i) ((t i)^3*A i)
      (mul_ne_zero (pow_ne_zero _ (h i).twist_ne_zero) (h i).smooth)}
    (p : PrimeChange (s:=s) h i b.val v) :
    Nat.card (twistLocalH (A i) (s i) v) =
      Nat.card (Selmer.onePlaceImage (twistLoc (A i) (s i)) (twistKummer (A i) (s i)) v) ^ 2 ∧
    ∀ x ∈ nativeGroup (A i) (s i), twistLoc (A i) (s i) v x = 0 := by
  let ha := (h i).smooth
  let ht := (h i).twist_ne_zero
  let hs := p.smoothTwist i
  let hA := mul_ne_zero (pow_ne_zero 2 ht) ha
  let l := twistLoc (A i) (t i)
  let l' := twistLoc (A i) (s i)
  let W := twistKummer (A i) (t i)
  let W' := twistKummer (A i) (s i)
  let e := globalIdentification ha ht hs
  let ev := localIdentification ha ht hs
  have comm : ∀ j x, l' j (e x) = ev j (l j x) := localization_identification ha ht hs
  have away : ∀ j ≠ v, Selmer.pullConditions ev W' j = W j := p.away i
  have hb : b.val ∈ nativeGroup (A i) (t i) := by
    rw [nativeGroup_eq ha ht]
    exact b.property
  have onto : W v ≤ (Selmer.group l W).map (l v) := by
    obtain ⟨z, _, unique⟩ := (Nat.card_eq_two_iff' (0 : W v)).mp p.line
    let u : W v := ⟨l v b.val, Selmer.mem_group.mp hb v⟩
    have nonzero : u ≠ 0 := fun eq => p.otherNonzero (congrArg Subtype.val eq)
    intro x hx
    by_cases hz : x = 0
    · exact hz ▸ ((Selmer.group l W).map (l v)).zero_mem
    have eq : u = ⟨x, hx⟩ :=
      (unique u nonzero).trans (unique ⟨x, hx⟩ (fun eq => hz (congrArg Subtype.val eq))).symm
    exact ⟨b.val, hb, congrArg Subtype.val eq⟩
  obtain ⟨B, recip, lag⟩ := tate_pairings ((t i)^2*A i) ((t i)^3*A i) hA
  have order : Nat.card (twistLocalH (A i) (t i) v) = Nat.card (W v) ^ 2 := by
    let : (shortModel ((t i)^2*A i) ((t i)^3*A i)).IsElliptic := shortModel_elliptic hA
    let E := (shortModel ((t i)^2*A i) ((t i)^3*A i)).map (inclusion v)
    exact (MilneLocalEuler.elliptic_localH_card v E).2.trans
      (congrArg (· ^ 2) (MilneTate.elliptic_localKummer_card v E).symm)
  exact Selmer.onePlaceImage_card_square_after_surgery l l' W W' e ev comm recip lag
    v away p.transverse onto order

/-- At the companion prime the singleton image order is automatic. -/
theorem PrimeChange.inactive_singleton_order {A t s : Bool → F}
    {h : ∀ i, MarkedSelmerClass (A i) (t i)} {i : Bool} {v : Place k}
    {b : twistGlobalH (A i) (t i)} (p : PrimeChange (s:=s) h i b v) :
    Nat.card (twistLocalH (A (!i)) (s (!i)) v) =
      Nat.card (Selmer.onePlaceImage (twistLoc (A (!i)) (s (!i)))
        (twistKummer (A (!i)) (s (!i))) v) ^ 2 := by
  let : Subsingleton (twistLocalH (A (!i)) (t (!i)) v) := p.inactive
  let ev := localIdentification (h (!i)).smooth (h (!i)).twist_ne_zero (p.smoothTwist (!i)) v
  let : Subsingleton (twistLocalH (A (!i)) (s (!i)) v) := ev.symm.injective.subsingleton
  exact Selmer.onePlaceImage_card_square_of_subsingleton _ _ v

end
end Fpt.CharThree
