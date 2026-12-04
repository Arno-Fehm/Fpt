import Fpt.References.MilneArithmeticDuality
import Fpt.Section03.CharThree.TwistLocalisation
import Fpt.Section03.CharThree.SquareTwistKummer
import Fpt.Section03.CharThree.SimultaneousDescent

/-! The one-prime computation on the actual two-Selmer groups. The
quadratic-twist identification of their cochains commutes with localization.
The finite groups may therefore be compared one completion at a time. -/
namespace Fpt.CharThree
noncomputable section
open Fpt.MilneDuality Fpt.CompletedPlace Fpt.EllipticGalois
attribute [local instance] Classical.decEq
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000
variable {k : Type} [Field k] [CharP k 3]
local notation "F" => RatFunc k

private def linearTwo {U V : Type*} [AddCommGroup U] [AddCommGroup V] [Module (ZMod 2) U]
    [Module (ZMod 2) V] (e : U ≃+ V) : U ≃ₗ[ZMod 2] V where
  __ := e
  map_smul' := ZMod.map_smul e

private local instance placeChar (P : Place k) : CharP (FieldAt P) 3 :=
  ((inclusion P).charP_iff_charP 3).mp inferInstance

abbrev twistGlobalH (a t : F) := globalH (t^2*a) (t^3*a)
abbrev twistLocalH (a t : F) := localH (t^2*a) (t^3*a)
abbrev twistLoc (a t : F) := localization (t^2*a) (t^3*a)
abbrev twistKummer (a t : F) := localKummer (t^2*a) (t^3*a)

def globalIdentification {a t s : F} (ha : a≠0) (ht : t≠0) (hs : s≠0) :
    twistGlobalH a t ≃ₗ[ZMod 2] twistGlobalH a s :=
  linearTwo (absoluteTwistHOneTwo ha ht hs)

def localIdentification {a t s : F} (ha : a≠0) (ht : t≠0) (hs : s≠0) (P : Place k) :
    twistLocalH a t P ≃ₗ[ZMod 2] twistLocalH a s P :=
  linearTwo (mappedTwistHOneTwo (inclusion P) ha ht hs)

theorem localization_identification {a t s : F} (ha : a≠0) (ht : t≠0) (hs : s≠0)
    (P : Place k) (x : twistGlobalH a t) :
    twistLoc a s P (globalIdentification ha ht hs x)=localIdentification ha ht hs P (twistLoc a t P x) :=
  fieldLocalisation_absoluteTwist (inclusion P) ha ht hs x

def pulledKummer {a t s : F} (ha : a≠0) (ht : t≠0) (hs : s≠0) (P : Place k) :
    Submodule (ZMod 2) (twistLocalH a t P) :=
  (twistKummer a s P).comap (localIdentification ha ht hs P).toLinearMap

/-- At infinity and the old bad primes it is enough that the new
twisting factor be a local square. -/
theorem pulledKummer_of_square {a t s : F} (ha : a≠0) (ht : t≠0) (hs : s≠0)
    (P : Place k) (sq : IsSquare (inclusion P s/inclusion P t)) :
    pulledKummer ha ht hs P=twistKummer a t P := by
  apply Submodule.ext
  exact fun x => mappedTwistHOneTwo_square_forget_iff (inclusion P) ha ht hs sq x

theorem pulledKummer_of_vanishing {a t s : F} (ha : a≠0) (ht : t≠0) (hs : s≠0)
    (P : Place k) [Subsingleton (twistLocalH a t P)] :
    pulledKummer ha ht hs P=twistKummer a t P := Subsingleton.elim _ _

abbrev nativeGroup (a t : F) := Selmer.group (k:=ZMod 2) (C:=twistGlobalH a t)
  (H:=twistLocalH a t) (twistLoc a t) (twistKummer a t)

theorem nativeGroup_eq {a t : F} (ha : a≠0) (ht : t≠0) :
    nativeGroup a t=AddSubgroup.toZModSubmodule 2
      (selmerGroup (t^2*a) (t^3*a) (mul_ne_zero (pow_ne_zero _ ht) ha)) := selmer_eq .. 

private theorem marked_of_native {a t s : F} (h : MarkedSelmerClass a t) (hs : s≠0)
    (hm : globalIdentification h.smooth h.twist_ne_zero hs (absoluteBranchClass h.smooth h.twist_ne_zero)
      ∈ nativeGroup a s) : MarkedSelmerClass a s := by
  change absoluteTwistHOneTwo h.smooth h.twist_ne_zero hs
    (absoluteBranchClass h.smooth h.twist_ne_zero) ∈ nativeGroup a s at hm
  rw [absoluteTwistHOneTwo_branch,nativeGroup_eq h.smooth hs] at hm
  refine ⟨h.smooth,hs,?_,hm⟩
  rw [←absoluteTwistHOneTwo_branch h.smooth h.twist_ne_zero hs]
  intro hz
  apply h.nonzero
  apply (absoluteTwistHOneTwo h.smooth h.twist_ne_zero hs).injective
  simpa only [map_zero] using hz

private theorem marked_mem_native {a t : F} (h : MarkedSelmerClass a t) :
    absoluteBranchClass h.smooth h.twist_ne_zero ∈ nativeGroup a t := by
  rw [nativeGroup_eq h.smooth h.twist_ne_zero]
  exact h.marked

private theorem card_native {a t : F} (h : MarkedSelmerClass a t) :
    Nat.card (nativeGroup a t)=h.order := by rw [nativeGroup_eq h.smooth h.twist_ne_zero]; rfl

/-- The companion retains its marked class and its entire Selmer order. -/
theorem inactive_twist {a t s : F} (h : MarkedSelmerClass a t) (hs : s≠0)
    (same : ∀ P, pulledKummer h.smooth h.twist_ne_zero hs P=twistKummer a t P) :
    ∃ h' : MarkedSelmerClass a s, h'.order=h.order := by
  obtain ⟨mark,card⟩ := Selmer.unchanged_card (twistLoc a t) (twistLoc a s)
    (globalIdentification h.smooth h.twist_ne_zero hs) (localIdentification h.smooth h.twist_ne_zero hs)
    (localization_identification h.smooth h.twist_ne_zero hs) (twistKummer a t) (twistKummer a s)
    same _ (marked_mem_native h)
  let h' := marked_of_native h hs mark
  exact ⟨h',(card_native h').symm.trans (card.trans (card_native h))⟩

/-- At the active curve, a transverse prime retaining the branch class
removes the second class from the actual Selmer group. -/
theorem active_twist [Finite k] {a t s : F} (h : MarkedSelmerClass a t) (hs : s≠0)
    (b : selmerGroup (t^2*a) (t^3*a) (mul_ne_zero (pow_ne_zero _ h.twist_ne_zero) h.smooth))
    (v : Place k) (away : ∀ P≠v, pulledKummer h.smooth h.twist_ne_zero hs P=twistKummer a t P)
    (trans : Disjoint (twistKummer a t v) (pulledKummer h.smooth h.twist_ne_zero hs v))
    (size : Nat.card (twistKummer a t v)=2)
    (mark0 : twistLoc a t v (absoluteBranchClass h.smooth h.twist_ne_zero)=0)
    (nonzero : twistLoc a t v b.val≠0) :
    ∃ h' : MarkedSelmerClass a s, h'.order<h.order := by
  have hA := mul_ne_zero (pow_ne_zero 2 h.twist_ne_zero) h.smooth
  obtain ⟨B,recip,lag⟩ := tate_pairings (t^2*a) (t^3*a) hA
  have f : Finite (nativeGroup a t) := by
    rw [nativeGroup_eq h.smooth h.twist_ne_zero]
    exact finite_selmer _ _ hA
  have hb : b.val∈nativeGroup a t := by rw [nativeGroup_eq h.smooth h.twist_ne_zero]; exact b.property
  obtain ⟨mark,dec⟩ := Selmer.decreases_card (twistLoc a t) (twistLoc a s)
    (globalIdentification h.smooth h.twist_ne_zero hs) (localIdentification h.smooth h.twist_ne_zero hs)
    (localization_identification h.smooth h.twist_ne_zero hs) (twistKummer a t) (twistKummer a s)
    B recip lag away trans size _ _ (marked_mem_native h) hb mark0 nonzero
  let h' := marked_of_native h hs mark
  exact ⟨h',by rwa [←card_native h',←card_native h]⟩

end
end Fpt.CharThree
