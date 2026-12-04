import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Splitting the commuting part of a theta extension on geometric points. -/
namespace Fpt.MilneConstant
open CategoryTheory
noncomputable section

private theorem kernel_retraction_section {G H : Type*} [Group G] [Group H]
    (p : G →* H) (onto : Function.Surjective p) (r : G →* p.ker)
    (retract : ∀ a : p.ker, r a = a) :
    ∃ s : H →* G, Function.RightInverse s p := by
  let q : r.ker →* H := p.comp r.ker.subtype
  have inj : Function.Injective q := (injective_iff_map_eq_one q).mpr fun x hx => by
    let a : p.ker := ⟨x.val, hx⟩
    have ha : a = 1 := (retract a).symm.trans x.property
    exact Subtype.ext (congrArg (fun z : p.ker => (z : G)) ha)
  have sur : Function.Surjective q := by
    intro h
    obtain ⟨g, rfl⟩ := onto h
    refine ⟨⟨g / (r g).val, ?_⟩, ?_⟩
    · change r (g / (r g).val) = 1
      rw [map_div, retract, div_self']
    · change p (g / (r g).val) = p g
      rw [map_div, (r g).property, div_one]
  let e := MulEquiv.ofBijective q ⟨inj, sur⟩
  exact ⟨r.ker.subtype.comp e.symm.toMonoidHom, fun h => e.apply_symm_apply h⟩

/-- Over an algebraically closed field, vanishing of the commutator on a
theta extension gives compatible lifts of every element of its quotient. -/
theorem theta_extension_section_of_commute {K G H : Type*} [Field K] [IsAlgClosed K]
    [Group G] [Group H] (p : G →* H) (onto : Function.Surjective p)
    (scalars : Kˣ ≃* p.ker) (commute : ∀ a b : G, Commute a b) :
    ∃ s : H →* G, Function.RightInverse s p := by
  let : CommGroup G := { ‹Group G› with mul_comm := fun a b => (commute a b).eq }
  let : DivisibleBy (Additive p.ker) ℕ :=
    divisibleByOfSMulRightSurj _ _ fun {n} hn a => by
      let u := scalars.symm a.toMul
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u : K) (Nat.pos_of_ne_zero hn)
      have hzero : z ≠ 0 := fun h => u.ne_zero (by simpa [h, zero_pow hn] using hz.symm)
      let v := Units.mk0 z hzero
      have hv : v ^ n = u := Units.ext hz
      refine ⟨Additive.ofMul (scalars v), ?_⟩
      exact congrArg Additive.ofMul ((map_pow scalars v n).symm.trans
        ((congrArg scalars hv).trans (scalars.apply_symm_apply _)))
  let : DivisibleBy (Additive p.ker) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  let i := AddCommGrpCat.ofHom p.ker.subtype.toAdditive
  have : Mono i := (AddCommGrpCat.mono_iff_injective i).mpr Subtype.val_injective
  let r := Injective.factorThru (𝟙 (AddCommGrpCat.of (Additive p.ker))) i
  apply kernel_retraction_section p onto (MonoidHom.toAdditive.symm r.hom)
  intro a
  exact congrArg (fun f => (f : AddCommGrpCat.of (Additive p.ker) ⟶
    AddCommGrpCat.of (Additive p.ker)) (Additive.ofMul a))
    (Injective.comp_factorThru (𝟙 _) i)

end
end Fpt.MilneConstant
