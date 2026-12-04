import Fpt.References.PoonenStoll.AngularDivisionFiber
import Fpt.References.PoonenStoll.Primary
import Fpt.References.PoonenStoll.PrimaryTorsion
import Fpt.References.PoonenStoll.CanonicalEvaluation

/-! The two-primary application only needs right additivity of the row,
the diagonal calculation and a two-power bound on its values. These
suffice to test the full left radical on a generator of a cyclic group. -/

namespace Fpt.PoonenStoll
open Fpt.Kummer
noncomputable section
variable {A T : Type*} [AddCommGroup A] [AddCommGroup T]
local notation "A₂" => AddCommGroup.primaryComponent A 2

theorem primary_trivial_of_right_rows [Finite A₂] (row : A → A →+ T)
    (torsion : ∀ x : A, IsOfFinAddOrder x) (diag : ∀ x : A, row x x = 0)
    (order : ∀ x : A₂, ∃ n : ℕ, ∀ y : A, (2 ^ n : ℕ) • row x.val y = 0)
    (radical : ∀ x : A, (∀ y : A, row x y = 0) → ∀ n : ℕ, ∃ y : A, (2 ^ n : ℕ) • y = x)
    (small : Nat.card (torsionTwo A₂) ≤ 2) : Subsingleton A₂ := by
  have elem (z : A₂) : ∃ n : ℕ, (2 ^ n : ℕ) • z = 0 := by
    obtain ⟨n,hn⟩ := z.property
    exact ⟨n, Subtype.ext hn⟩
  let : IsAddCyclic A₂ := Selmer.cyclic_of_small_two_torsion elem small
  obtain ⟨g,hg⟩ := IsAddCyclic.exists_generator (α := A₂)
  have primary_zero (y : A₂) : row g.val y.val = 0 := by
    obtain ⟨i,rfl⟩ := hg y
    change row g.val (i • g.val) = 0
    rw [map_zsmul, diag, zsmul_zero]
  have all_zero (y : A) : row g.val y = 0 := by
    obtain ⟨r,hr⟩ := order g
    obtain ⟨n,hn,hny⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (torsion y)
    obtain ⟨s,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    have hy : m • y ∈ A₂ := ⟨s, by rwa [← mul_nsmul, Nat.mul_comm]⟩
    have hz : m • row g.val y = 0 := (map_nsmul (row g.val) m y).symm.trans (primary_zero ⟨_,hy⟩)
    have dvd := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hr y)) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz)
    rw [hm.coprime_two_left.pow_left r] at dvd
    simpa only [one_nsmul] using addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd
  have hg0 := twoPrimary_eq_zero_of_divisible g (radical g.val all_zero)
  have zero (u : A₂) : u = 0 := by
    obtain ⟨i,hi⟩ := hg u
    rw [← hi]
    change i • g = 0
    rw [hg0, zsmul_zero]
  exact ⟨fun u v => (zero u).trans (zero v).symm⟩

namespace HomogeneousSpace
open Fpt.CharThree Fpt.EllipticGalois
open scoped WeierstrassCurve.Affine
attribute [local instance] Classical.decEq
set_option maxHeartbeats 600000
variable {k : Type} [Field k] [CharP k 3] {a b : RatFunc k} (ha : a ≠ 0)
local notation "S" => SeparableClosure (RatFunc k)
local notation "W" => shortModel a b
include ha

theorem sha_fixed_divisor_of_two_power (x : shaGroup a b) (n : ℕ) (killed : (2 ^ n : ℕ) • x = 0) :
    ∃ D : Divisor.Divisors (representative a b x), Divisor.degree (representative a b x) D = (4 ^ n : ℕ) ∧
      ∀ σ : Gal(S/RatFunc k), σ • D = D := by
  let : (W).IsElliptic := shortModel_elliptic ha
  let : NeZero (2 : S) := ⟨by
    intro eq
    have h := CharP.cast_eq_zero S 3
    have : (1 : S) = 0 := by linear_combination h - eq
    exact one_ne_zero this⟩
  let E := (W).map (algebraMap (RatFunc k) S)
  have four : Nat.card (torsionTwo (Points W S)) = 4 := Fpt.MilneLocalEuler.card_twoTorsion E.toAffine
  apply Divisor.exists_fixed_divisor_of_two_power (geometric_doubling a b ha) four (representative a b x) n
  rw [representative_spec]
  exact congrArg Subtype.val killed

end HomogeneousSpace
end
end Fpt.PoonenStoll
