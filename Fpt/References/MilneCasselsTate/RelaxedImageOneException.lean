import Fpt.References.MilneCasselsTate.RelaxedImage

/-! Project the relaxed image onto the Kummer quotients away from one
place. Singleton witnesses give surjectivity there, and the kernel is the
single-place relaxed image at the distinguished place. -/
namespace Fpt.Selmer
noncomputable section
attribute [local instance] Classical.decEq

variable {I C : Type*} [AddCommGroup C] [Module (ZMod 2) C]
    {H : I → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module (ZMod 2) (H i)]
    (loc : ∀ i, C →ₗ[ZMod 2] H i) (W : ∀ i, Submodule (ZMod 2) (H i))

private def eraseQuotientMap (S : Finset I) (p : I) :
    relaxedImage loc W S →ₗ[ZMod 2] (∀ i : S.erase p, H i ⧸ W i) :=
  (LinearMap.pi fun i : S.erase p => (W i).mkQ.comp
    (LinearMap.proj (⟨i.val, Finset.mem_of_mem_erase i.property⟩ : S))).domRestrict _

private theorem kernel_class_at_other_places (S : Finset I) (p : I)
    (u : (eraseQuotientMap loc W S p).ker) (x : C)
    (outside : ∀ i ∉ S, loc i x ∈ W i) (rep : (fun i : S => loc i x) = u.val.val) :
    ∀ i ≠ p, loc i x ∈ W i := by
  intro i hi
  by_cases hs : i ∈ S
  · let j : S.erase p := ⟨i, Finset.mem_erase.mpr ⟨hi, hs⟩⟩
    have h := congrFun (LinearMap.mem_ker.mp u.property) j
    change (W i).mkQ (u.val.val ⟨i, hs⟩) = 0 at h
    rw [← congrFun rep (⟨i, hs⟩ : S)] at h
    exact (Submodule.Quotient.mk_eq_zero _).mp h
  · exact outside i hs

private def eraseQuotientKernelEquiv (S : Finset I) (p : I) (hp : p ∈ S)
    (zero : ∀ i ∈ S, i ≠ p → ∀ x ∈ group loc W, loc i x = 0) :
    (eraseQuotientMap loc W S p).ker ≃ₗ[ZMod 2] onePlaceImage loc W p := by
  let q := eraseQuotientMap loc W S p
  let f : q.ker →ₗ[ZMod 2] H p :=
    (LinearMap.proj (⟨p, hp⟩ : S)).comp ((relaxedImage loc W S).subtype.comp q.ker.subtype)
  let f' : q.ker →ₗ[ZMod 2] onePlaceImage loc W p := f.codRestrict _ (fun u => by
    obtain ⟨x, outside, rep⟩ := (mem_relaxedImage loc W S).mp u.val.property
    exact (mem_onePlaceImage loc W).mpr
      ⟨x, kernel_class_at_other_places loc W S p u x outside rep, congrFun rep (⟨p, hp⟩ : S)⟩)
  apply LinearEquiv.ofBijective f'
  constructor
  · intro u v huv
    have zero_of_map_zero (w : q.ker) (hw : f' w = 0) : w = 0 := by
      obtain ⟨x, outside, rep⟩ := (mem_relaxedImage loc W S).mp w.val.property
      have xp : loc p x = 0 := (congrFun rep (⟨p, hp⟩ : S)).trans
        (congrArg (fun z : onePlaceImage loc W p => z.val) hw)
      have other := kernel_class_at_other_places loc W S p w x outside rep
      have sel : x ∈ group loc W := mem_group.mpr fun i => by
        by_cases hi : i = p
        · subst i
          rw [xp]
          exact (W p).zero_mem
        · exact other i hi
      apply Subtype.ext
      apply Subtype.ext
      refine rep.symm.trans (funext fun i => ?_)
      by_cases hi : (i : I) = p
      · exact hi ▸ xp
      · exact zero i i.property hi x sel
    exact sub_eq_zero.mp (zero_of_map_zero (u - v)
      ((f'.map_sub u v).trans (sub_eq_zero.mpr huv)))
  · intro u
    obtain ⟨x, other, xp⟩ := (mem_onePlaceImage loc W).mp u.property
    let v : relaxedImage loc W S := ⟨fun i => loc i x, (mem_relaxedImage loc W S).mpr
      ⟨x, fun i hi => other i (fun eq => hi (eq ▸ hp)), rfl⟩⟩
    have hv : q v = 0 := by
      funext i
      exact (Submodule.Quotient.mk_eq_zero _).mpr (other i (Finset.mem_erase.mp i.property).1)
    exact ⟨⟨v, hv⟩, Subtype.ext xp⟩

variable [∀ i, Finite (H i)]

private theorem eraseQuotient_surjective (S : Finset I) (p : I)
    (zero : ∀ i ∈ S, i ≠ p → ∀ x ∈ group loc W, loc i x = 0)
    (singleton : ∀ i ∈ S, Nat.card (H i) = Nat.card (onePlaceImage loc W i) ^ 2)
    (kummer : ∀ i ∈ S, Nat.card (H i) = Nat.card (W i) ^ 2) :
    Function.Surjective (eraseQuotientMap loc W S p) := by
  let T := S.erase p
  have zeroT (i : I) (hi : i ∈ T) := zero i (Finset.mem_of_mem_erase hi) (Finset.mem_erase.mp hi).1
  let e := relaxedImageQuotientEquiv loc W T zeroT
    (fun i hi => singleton i (Finset.mem_of_mem_erase hi))
    (fun i hi => kummer i (Finset.mem_of_mem_erase hi))
  intro b
  obtain ⟨u, hu⟩ := e.surjective b
  obtain ⟨x, outside, rep⟩ := (mem_relaxedImage loc W T).mp u.property
  let v : relaxedImage loc W S := ⟨fun i => loc i x, (mem_relaxedImage loc W S).mpr
    ⟨x, fun i hi => outside i (fun hm => hi (Finset.mem_of_mem_erase hm)), rfl⟩⟩
  refine ⟨v, funext fun i => ?_⟩
  have h := congrFun hu i
  change (W i).mkQ (u.val i) = b i at h
  exact (congrArg (W i).mkQ (congrFun rep i)).trans h

/-- Singleton orders give the square-root order when all ordinary Selmer
localizations on the finite set vanish away from a distinguished place. -/
theorem relaxedImage_card_square_of_zero_away (S : Finset I) (p : I) (hp : p ∈ S)
    (zero : ∀ i ∈ S, i ≠ p → ∀ x ∈ group loc W, loc i x = 0)
    (singleton : ∀ i ∈ S, Nat.card (H i) = Nat.card (onePlaceImage loc W i) ^ 2)
    (kummer : ∀ i ∈ S, Nat.card (H i) = Nat.card (W i) ^ 2) :
    Nat.card (∀ i : S, H i) = Nat.card (relaxedImage loc W S) ^ 2 := by
  let T := S.erase p
  let q := eraseQuotientMap loc W S p
  have zeroT (i : I) (hi : i ∈ T) := zero i (Finset.mem_of_mem_erase hi) (Finset.mem_erase.mp hi).1
  have singletonT (i : I) (hi : i ∈ T) := singleton i (Finset.mem_of_mem_erase hi)
  have kummerT (i : I) (hi : i ∈ T) := kummer i (Finset.mem_of_mem_erase hi)
  have onto := eraseQuotient_surjective loc W S p zero singleton kummer
  have rangeCard : Nat.card q.range = Nat.card (∀ i : T, H i ⧸ W i) := by
    apply Nat.card_congr
    refine Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun z => ?_⟩
    obtain ⟨u, rfl⟩ := onto z
    exact ⟨⟨q u, ⟨u, rfl⟩⟩, rfl⟩
  have kerCard : Nat.card q.ker = Nat.card (onePlaceImage loc W p) :=
    Nat.card_congr (eraseQuotientKernelEquiv loc W S p hp zero).toEquiv
  have card : Nat.card q.ker * Nat.card q.range = Nat.card (relaxedImage loc W S) :=
    AddSubgroup.card_ker_mul_card_range q.toAddMonoidHom
  have imageCard : Nat.card (relaxedImage loc W S) =
      Nat.card (onePlaceImage loc W p) * Nat.card (relaxedImage loc W T) := by
    rw [← card, kerCard, rangeCard]
    exact congrArg (Nat.card (onePlaceImage loc W p) * ·)
      (Nat.card_congr (relaxedImageQuotientEquiv loc W T zeroT singletonT kummerT).symm.toEquiv)
  have productCard : Nat.card (∀ i : S, H i) = Nat.card (∀ i : T, H i) * Nat.card (H p) := by
    calc
      _ = ∏ i ∈ S, Nat.card (H i) := Nat.card_pi.trans (Finset.prod_coe_sort S fun i => Nat.card (H i))
      _ = (∏ i ∈ T, Nat.card (H i)) * Nat.card (H p) :=
        (Finset.prod_erase_mul S (fun i => Nat.card (H i)) hp).symm
      _ = _ := congrArg (· * Nat.card (H p))
        ((Finset.prod_coe_sort T fun i => Nat.card (H i)).symm.trans Nat.card_pi.symm)
  rw [productCard, relaxedImage_card_square loc W T zeroT singletonT kummerT,
    singleton p hp, imageCard, mul_pow, Nat.mul_comm]

end
end Fpt.Selmer

namespace Fpt.MilneDuality
open Fpt.CharThree Fpt.CompletedPlace Fpt.EllipticGalois Fpt.Kummer
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
variable {k : Type} [Field k] [CharP k 3] [Finite k] (a b : RatFunc k)

/-- In the order-two Selmer case at most one place may have a nonzero
localization of the generator, provided the singleton orders are known. -/
theorem relaxedImage_card_square_of_generator_zero_away (ha : a ≠ 0) (S : Finset (Place k))
    (p : Place k) (rank : Nat.card (selmerGroup a b ha) = 2) (t : selmerGroup a b ha) (ht : t ≠ 0)
    (zero : ∀ i ∈ S, i ≠ p → localization a b i t.val = 0)
    (singleton : ∀ i ∈ S, Nat.card (localH a b i) =
      Nat.card (Selmer.onePlaceImage (localization a b) (localKummer a b) i) ^ 2) :
    Nat.card (∀ i : S, localH a b i) =
      Nat.card (Selmer.relaxedImage (localization a b) (localKummer a b) S) ^ 2 := by
  by_cases hp : p ∈ S
  · let : (shortModel a b).IsElliptic := shortModel_elliptic ha
    let (i : Place k) : Finite (localH a b i) :=
      (MilneLocalEuler.elliptic_localH_card i ((shortModel a b).map (inclusion i))).1
    refine Selmer.relaxedImage_card_square_of_zero_away (localization a b) (localKummer a b)
      S p hp ?_ singleton ?_
    · intro i hi hip x hx
      rw [selmer_eq a b ha, AddSubgroup.mem_toZModSubmodule] at hx
      let u : selmerGroup a b ha := ⟨x, hx⟩
      obtain ⟨v, _, exhaustive⟩ := (Nat.card_eq_two_iff' (0 : selmerGroup a b ha)).mp rank
      change localization a b i u.val = 0
      by_cases hu : u = 0
      · rw [hu]
        exact map_zero _
      · rw [(exhaustive u hu).trans (exhaustive t ht).symm]
        exact zero i hi hip
    · intro i _
      let E := (shortModel a b).map (inclusion i)
      exact (MilneLocalEuler.elliptic_localH_card i E).2.trans
        (congrArg (· ^ 2) (MilneTate.elliptic_localKummer_card i E).symm)
  · exact relaxedImage_card_square_of_generator_zero a b ha S rank t ht
      (fun i hi => zero i hi (fun eq => hp (eq ▸ hi))) singleton

end
end Fpt.MilneDuality
