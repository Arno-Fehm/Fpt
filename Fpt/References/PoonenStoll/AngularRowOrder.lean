import Fpt.References.PoonenStoll.AngularLocalMultiple
import Fpt.References.PoonenStoll.AngularPrimary

/-! A rational divisor of degree `d` on the first torsor kills every
value of its homogeneous-space row. Evaluation on the divisor identifies
the local multiple with the restriction of one global Brauer class. -/

namespace Fpt.PoonenStoll.HomogeneousSpace
open Fpt.CharThree Fpt.Kummer Fpt.EllipticGalois Fpt.CompletedPlace EllipticFunction Connecting
open scoped DirectSum
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000
set_option quotPrecheck false
variable {k : Type} [Field k] [CharP k 3] {a b : RatFunc k} (ha : a ≠ 0) (r : ReciprocityData k)
local notation "K" => RatFunc k
local notation "W" => shortModel a b
local notation "G" => Gal(SeparableClosure K/K)

theorem canonicalRow_annihilated_by_degree (x y : shaGroup a b) (lifts : HasLifts ha x)
    (D : Divisor.Divisors (representative a b x))
    (fixed : ∀ σ : G, σ • D = D) : Divisor.degree (representative a b x) D • canonicalRow ha r x lifts y = 0 := by
  let z := representative a b x
  let δ := Divisor.degree z D
  let : (W).IsElliptic := shortModel_elliptic ha
  obtain ⟨c,⟨lift⟩⟩ := lifts y
  let f : hTwo G (torsorFunctionFieldAction W z).Functions := QuotientAddGroup.mk' _ lift.functions
  let g := divisorHTwo W z D fixed f
  have h (v : Place k) : δ • c v = r.localize g v :=
    (degree_local_scalar W z D fixed (inclusion v) f (c v) (lift.localizes v)).trans (r.localize_apply g v).symm
  have global : δ • c = r.localize g := by ext v; exact h v
  rw [canonicalRow_eq_sum ha r x y lifts lift, ← map_zsmul]
  exact (congrArg r.total global).trans (r.reciprocity g)

theorem canonicalRow_two_power_order (x : shaGroup a b) (lifts : HasLifts ha x) (n : ℕ)
    (killed : (2 ^ n : ℕ) • x = 0) (y : shaGroup a b) : (4 ^ n : ℕ) • canonicalRow ha r x lifts y = 0 := by
  obtain ⟨D,hd,fixed⟩ := sha_fixed_divisor_of_two_power ha x n killed
  simpa only [hd, natCast_zsmul] using canonicalRow_annihilated_by_degree ha r x y lifts D fixed

theorem canonicalRow_zero_left (lifts : HasLifts ha (0 : shaGroup a b)) (y : shaGroup a b) :
    canonicalRow ha r 0 lifts y = 0 := by
  simpa using canonicalRow_two_power_order ha r 0 lifts 0 (nsmul_zero _) y

private theorem primary_row_order (x : primarySha a b) (lifts : HasLifts ha x.val) :
    ∃ n : ℕ, ∀ y : shaGroup a b, (2 ^ n : ℕ) • canonicalRow ha r x.val lifts y = 0 := by
  obtain ⟨n,hn⟩ := x.property
  refine ⟨2*n, fun y => ?_⟩
  rw [pow_mul]
  exact canonicalRow_two_power_order ha r x.val lifts n hn y

/-- For the characteristic-three application, the divisible-kernel
theorem on the actual homogeneous-space rows already suffices. -/
theorem twoPrimary_trivial_of_canonicalRow_kernel
    (lifts : ∀ x : shaGroup a b, HasLifts ha x)
    [Finite (primarySha a b)]
    (kernel : ∀ x : shaGroup a b, (∀ y, canonicalRow ha r x (lifts x) y = 0) →
      ∀ n : ℕ, ∃ y : shaGroup a b, (2 ^ n : ℕ) • y = x)
    (small : Nat.card (torsionTwo (primarySha a b)) ≤ 2) : Subsingleton (primarySha a b) :=
  primary_trivial_of_right_rows (A := ↥(shaGroup a b)) (T := QModZ) (fun x => canonicalRow ha r x (lifts x))
    (sha_isOfFinAddOrder a b) (fun x => canonicalRow_self ha r x (lifts x))
    (fun x => primary_row_order ha r x (lifts x.val)) kernel small

end
end Fpt.PoonenStoll.HomogeneousSpace
