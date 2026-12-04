import Fpt.References.MilneCasselsTate.SelmerCorrection
import Fpt.References.MilneTate.KummerDimension

/-! At a finite set of places the obstruction to correcting local representatives
can be tested against the ordinary Selmer group. The global input is the order
of the localization image of classes satisfying the conditions outside the set. -/
namespace Fpt.Selmer
open Module
noncomputable section
attribute [local instance] Classical.decEq

variable {I C : Type*} [AddCommGroup C] [Module (ZMod 2) C]
    {H : I → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module (ZMod 2) (H i)]
    (loc : ∀ i, C →ₗ[ZMod 2] H i) (W : ∀ i, Submodule (ZMod 2) (H i)) (S : Finset I)

/-- Localizations on S of global classes satisfying the local conditions off S. -/
def relaxedImage : Submodule (ZMod 2) (∀ i : S, H i) :=
  (group loc (fun i => if i ∈ S then ⊤ else W i)).map (LinearMap.pi fun i : S => loc i)

theorem mem_relaxedImage {v : ∀ i : S, H i} : v ∈ relaxedImage loc W S ↔
    ∃ t : C, (∀ i ∉ S, loc i t ∈ W i) ∧ (fun i : S => loc i t) = v := by
  constructor
  · rintro ⟨t, ht, eq⟩
    exact ⟨t, fun i hi => by simpa [hi] using (mem_group.mp ht i), eq⟩
  · rintro ⟨t, ht, eq⟩
    refine ⟨t, mem_group.mpr (fun i => ?_), eq⟩
    by_cases hi : i ∈ S <;> simp [hi, ht]

variable (B : ∀ i, H i →ₗ[ZMod 2] Dual (ZMod 2) (H i))
    (perfect : ∀ i, Function.Bijective (B i))

private def sumPairing : (∀ i : S, H i) ≃ₗ[ZMod 2] Dual (ZMod 2) (∀ i : S, H i) :=
  (LinearEquiv.piCongrRight fun i : S => LinearEquiv.ofBijective (B i) (perfect i)).trans
    (LinearMap.lsum (ZMod 2) (fun i : S => H i) (ZMod 2))

private theorem sumPairing_apply (u v : ∀ i : S, H i) :
    sumPairing S B perfect u v = ∑ i : S, B i (u i) (v i) := by
  simp [sumPairing, LinearMap.sum_apply]

private theorem sumPairing_single (u : ∀ i : S, H i) (i : S) (v : H i) :
    sumPairing S B perfect u (Pi.single i v) = B i (u i) v :=
  LinearMap.lsum_piSingle (ZMod 2) (fun i : S => H i) (ZMod 2) _ i v

private theorem sum_over_set (recip : Reciprocity loc B) (x y : C)
    (off : ∀ i ∉ S, B i (loc i x) (loc i y) = 0) :
    ∑ i ∈ S, B i (loc i x) (loc i y) = 0 := by
  obtain ⟨T, away, total⟩ := recip x y
  calc
    _ = ∑ i ∈ S ∪ T, B i (loc i x) (loc i y) := Finset.sum_subset Finset.subset_union_left (fun i _ => off i)
    _ = ∑ i ∈ T, B i (loc i x) (loc i y) := (Finset.sum_subset Finset.subset_union_right (fun i _ => away i)).symm
    _ = 0 := total

variable [∀ i, Finite (H i)]
include perfect in

/-- Reciprocity makes the relaxed image isotropic in the product of the
finite local pairings. Its squared order is at most the local product. -/
theorem relaxedImage_card_square_le (recip : Reciprocity loc B)
    (lag : ∀ i y, (∀ z ∈ W i, B i y z = 0) ↔ y ∈ W i) :
    Nat.card (relaxedImage loc W S) ^ 2 ≤ Nat.card (∀ i : S, H i) := by
  let L := relaxedImage loc W S
  let form := sumPairing S B perfect
  let f : (∀ i : S, H i) →ₗ[ZMod 2] Dual (ZMod 2) L := L.dualRestrict.comp form.toLinearMap
  have sur : Function.Surjective f := Subspace.dualRestrict_surjective.comp form.surjective
  have inc : L ≤ f.ker := by
    intro x hx
    apply LinearMap.ext
    intro y
    obtain ⟨a, ha, rfl⟩ := (mem_relaxedImage loc W S).mp hx
    obtain ⟨b, hb, eq⟩ := (mem_relaxedImage loc W S).mp y.property
    change form (fun i => loc i a) y.val = 0
    rw [← eq, show form = sumPairing S B perfect from rfl, sumPairing_apply,
      S.sum_coe_sort (fun i => B i (loc i a) (loc i b))]
    exact sum_over_set loc S B recip a b (fun i hi => (lag i _).mpr (ha i hi) _ (hb i hi))
  have e := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, Subspace.dual_finrank_eq] at e
  have bound := Submodule.finrank_mono inc
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := (∀ i : S, H i)),
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := L), sq, ← pow_add, Nat.card_zmod]
  exact Nat.pow_le_pow_right (by decide) (by omega)

include perfect in

/-- Local representatives lying in W off S can be corrected simultaneously
at every place precisely when they annihilate the Selmer group on S. -/
theorem correction_iff_selmer_sum (recip : Reciprocity loc B)
    (lag : ∀ i y, (∀ z ∈ W i, B i y z = 0) ↔ y ∈ W i)
    (size : Nat.card (∀ i : S, H i) = Nat.card (relaxedImage loc W S) ^ 2)
    (c : ∀ i, H i) (good : ∀ i ∉ S, c i ∈ W i) :
    (∃ t : C, ∀ i, c i - loc i t ∈ W i) ↔
      ∀ t ∈ group loc W, ∑ i : S, B i (c i) (loc i t) = 0 := by
  let L := relaxedImage loc W S
  let U := Submodule.pi Set.univ (fun i : S => W i)
  let form := sumPairing S B perfect
  have inU (v : ∀ i : S, H i) : v ∈ U ↔ ∀ i : S, v i ∈ W i := by
    simp [U, Submodule.mem_pi]
  have orthoL : ∀ u, form u ∈ L.dualAnnihilator ↔ u ∈ L := by
    intro u
    rw [Submodule.mem_dualAnnihilator]
    apply MilneTate.orthogonal_of_card_square L form.toLinearMap form.bijective _ size u
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := (mem_relaxedImage loc W S).mp hx
    obtain ⟨b, hb, rfl⟩ := (mem_relaxedImage loc W S).mp hy
    apply (sumPairing_apply S B perfect _ _).trans
    rw [S.sum_coe_sort (fun i => B i (loc i a) (loc i b))]
    exact sum_over_set loc S B recip a b (fun i hi => (lag i _).mpr (ha i hi) _ (hb i hi))
  have orthoU (u : ∀ i : S, H i) : form u ∈ U.dualAnnihilator ↔ u ∈ U := by
    rw [Submodule.mem_dualAnnihilator, inU]
    constructor
    · intro h i
      apply (lag i _).mp
      intro z hz
      rw [← sumPairing_single S B perfect u i z]
      apply h
      apply (inU _).mpr
      intro j
      by_cases eq : i = j
      · subst j; simpa using hz
      · simp [Pi.single_eq_of_ne (Ne.symm eq)]
    · intro h z hz
      rw [show form = sumPairing S B perfect from rfl, sumPairing_apply]
      exact Finset.sum_eq_zero fun i _ => (lag i _).mpr (h i) _ ((inU _).mp hz i)
  let v : ∀ i : S, H i := fun i => c i
  have crit := MilneDuality.correction_iff_orthogonal_intersection form.toLinearMap form.surjective L U orthoL orthoU v
  have left : (∃ t : C, ∀ i, c i - loc i t ∈ W i) ↔ ∃ z ∈ L, v - z ∈ U := by
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨fun i => loc i t, (mem_relaxedImage loc W S).mpr ⟨t, fun i hi => ?_, rfl⟩,
        (inU _).mpr (fun i => ht i)⟩
      simpa using (W i).sub_mem (good i hi) (ht i)
    · rintro ⟨z, hz, huz⟩
      obtain ⟨t, ht, rfl⟩ := (mem_relaxedImage loc W S).mp hz
      refine ⟨t, fun i => ?_⟩
      by_cases hi : i ∈ S
      · exact (inU _).mp huz ⟨i, hi⟩
      · exact (W i).sub_mem (good i hi) (ht i hi)
  refine left.trans (crit.trans ?_)
  constructor
  · intro h t ht
    have hL : (fun i : S => loc i t) ∈ L :=
      (mem_relaxedImage loc W S).mpr ⟨t, fun i _ => mem_group.mp ht i, rfl⟩
    exact (sumPairing_apply S B perfect _ _).symm.trans
      (h _ ⟨hL, (inU _).mpr (fun i => mem_group.mp ht i)⟩)
  · intro h z hz
    obtain ⟨t, ht, rfl⟩ := (mem_relaxedImage loc W S).mp hz.1
    apply (sumPairing_apply S B perfect _ _).trans
    apply h _ (mem_group.mpr ?_)
    intro i
    by_cases hi : i ∈ S
    · exact (inU _).mp hz.2 ⟨i, hi⟩
    · exact ht i hi

end
end Fpt.Selmer
