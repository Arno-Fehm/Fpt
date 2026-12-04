import Fpt.Section03.CharThree.SelmerLine
import Mathlib.Data.Nat.Factorization.Basic

/-! Restriction of a pairing on a torsion group to its finite two-primary
component. The arithmetic input from the kernel theorem is that a class in
the global left kernel can be divided by every power of two. -/

namespace Fpt.PoonenStoll

variable {A D : Type*} [AddCommGroup A] [AddCommGroup D]

local notation "A₂" => AddCommGroup.primaryComponent A 2

/-- Restriction of a biadditive pairing in both arguments. -/
def restrictTwoPrimary (B : A →+ A →+ D) : A₂ →+ A₂ →+ D where
  toFun x := (B x.val).comp (AddCommGroup.primaryComponent A 2).subtype
  map_zero' := by ext y; simp
  map_add' x y := by ext z; simp

@[simp] theorem restrictTwoPrimary_apply (B : A →+ A →+ D) (x y : A₂) :
    restrictTwoPrimary B x y = B x.val y.val := rfl

private theorem eq_zero_of_coprime_annihilators {a b : ℕ} (h : a.Coprime b)
    {z : D} (ha : a • z = 0) (hb : b • z = 0) : z = 0 := by
  have hd := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ha)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hb)
  rw [h] at hd
  simpa only [one_nsmul] using addOrderOf_dvd_iff_nsmul_eq_zero.mp hd

/-- A two-primary element pairs trivially with every element annihilated
by an odd integer. -/
theorem twoPrimary_pair_odd (B : A →+ A →+ D) (x : A₂) {y : A} {m : ℕ}
    (hm : Odd m) (hy : m • y = 0) : B x.val y = 0 := by
  obtain ⟨r, hr⟩ := x.property
  apply eq_zero_of_coprime_annihilators (hm.coprime_two_left.pow_left r)
  · simpa only [map_nsmul, AddMonoidHom.nsmul_apply, map_zero,
      AddMonoidHom.zero_apply] using congrArg (fun z => B z y) hr
  · simpa only [map_nsmul, map_zero] using congrArg (B x.val) hy

/-- In a torsion group, a two-primary element annihilates the whole group
as soon as it annihilates the two-primary component. -/
theorem twoPrimary_left_kernel (B : A →+ A →+ D) (torsion : ∀ y : A, IsOfFinAddOrder y)
    (x : A₂) (hx : ∀ y : A₂, restrictTwoPrimary B x y = 0) :
    ∀ y : A, B x.val y = 0 := by
  intro y
  obtain ⟨r, hr⟩ := x.property
  obtain ⟨n, hn, hny⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (torsion y)
  obtain ⟨s, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hy : m • y ∈ A₂ := ⟨s, by rwa [← mul_nsmul, Nat.mul_comm]⟩
  apply eq_zero_of_coprime_annihilators (hm.coprime_two_left.pow_left r)
  · simpa only [map_nsmul, AddMonoidHom.nsmul_apply, map_zero,
      AddMonoidHom.zero_apply] using congrArg (fun z => B z y) hr
  · simpa only [restrictTwoPrimary_apply, map_nsmul] using hx ⟨m • y, hy⟩

/-- In a finite two-primary component, an element divisible by every
power of two in the ambient group is zero. Every such division point
automatically has two-power order. -/
theorem twoPrimary_eq_zero_of_divisible [Finite A₂] (x : A₂)
    (hdiv : ∀ n : ℕ, ∃ y : A, (2 ^ n : ℕ) • y = x.val) : x = 0 := by
  let H := Multiplicative A₂
  have hg : IsPGroup 2 H := fun z => by
    obtain ⟨r, hr⟩ := (Multiplicative.toAdd z).property
    exact ⟨r, show Multiplicative.ofAdd ((2 ^ r : ℕ) • Multiplicative.toAdd z) = 1
      from congrArg Multiplicative.ofAdd (Subtype.ext hr)⟩
  obtain ⟨n, hn⟩ := isPGroup_iff_exists_pow_pow_eq_one.mp hg
  obtain ⟨y, hy⟩ := hdiv n
  obtain ⟨r, hr⟩ := x.property
  have hyp : y ∈ A₂ := ⟨n+r, by rw [pow_add, mul_nsmul, hy, hr]⟩
  have hann : (2 ^ n : ℕ) • (⟨y, hyp⟩ : A₂) = 0 :=
    congrArg Multiplicative.toAdd (hn (Multiplicative.ofAdd (⟨y, hyp⟩ : A₂)))
  exact Subtype.ext (hy.symm.trans (congrArg Subtype.val hann))

/-- The left kernel theorem for the ambient pairing implies genuine left
nondegeneracy on its finite two-primary component. Only the divisibility
direction of the kernel theorem is used. -/
theorem restrictTwoPrimary_nondegenerate [Finite A₂] (B : A →+ A →+ D)
    (torsion : ∀ x : A, IsOfFinAddOrder x)
    (ker_divisible : ∀ x : A, (∀ y : A, B x y = 0) →
      ∀ n : ℕ, ∃ y : A, (2 ^ n : ℕ) • y = x) :
    ∀ x : A₂, (∀ y : A₂, restrictTwoPrimary B x y = 0) → x = 0 :=
  fun x hx => twoPrimary_eq_zero_of_divisible x
    (ker_divisible x.val (twoPrimary_left_kernel B torsion x hx))

end Fpt.PoonenStoll
