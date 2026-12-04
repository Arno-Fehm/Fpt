import Fpt.References.PoonenStoll.Primary

/-! Two-power divisibility in the radical of a pairing on a torsion group
reduces to the radical of the two-primary pairing. -/
namespace Fpt.MilneDuality
open Fpt.PoonenStoll
variable {A D : Type*} [AddCommGroup A] [AddCommGroup D]
local notation "A₂" => AddCommGroup.primaryComponent A 2

def pairingOfSkewRows (row : A → A →+ D) (skew : ∀ x y, row x y = -row y x) : A →+ A →+ D :=
  AddMonoidHom.mk' row fun x y => AddMonoidHom.ext fun t => by
    change row (x+y) t = row x t + row y t
    calc
      row (x+y) t = -row t (x+y) := skew _ _
      _ = -row t x + -row t y := by rw [map_add, neg_add]
      _ = _ := congrArg₂ (· + ·) (skew x t).symm (skew y t).symm

theorem radical_division_of_primary (B : A →+ A →+ D) (torsion : ∀ x : A, IsOfFinAddOrder x)
    (divide : ∀ u : A₂, (∀ v : A₂, B u.val v.val = 0) →
      ∀ n : ℕ, ∃ d : A, (2 ^ n : ℕ) • d = u.val)
    {x : A} (hx : ∀ y, B x y = 0) (n : ℕ) : ∃ d : A, (2 ^ n : ℕ) • d = x := by
  obtain ⟨N, hN, hxN⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (torsion x)
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hN.ne'
  let u : A₂ := ⟨m • x, e, by rwa [← mul_nsmul, Nat.mul_comm]⟩
  have hu (v : A₂) : B u.val v.val = 0 := by
    change B (m • x) v.val = 0
    rw [map_nsmul, AddMonoidHom.nsmul_apply, hx, nsmul_zero]
  obtain ⟨d, hd⟩ := divide u hu n
  let N := 2 ^ n
  let q := QuotientAddGroup.mk' (nsmulAddMonoidHom (α := A) N).range
  have hq (y : A) : q (N • y) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨y, rfl⟩
  have hn : N • q x = 0 := (map_nsmul q N x).symm.trans (hq x)
  have ho : m • q x = 0 := (map_nsmul q m x).symm.trans
    ((congrArg q hd.symm).trans (hq d))
  have dvd := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ho)
  rw [show N.gcd m = 1 from hm.coprime_two_left.pow_left n] at dvd
  have hz : q x = 0 := by simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd
  exact (QuotientAddGroup.eq_zero_iff x).mp hz

end Fpt.MilneDuality
