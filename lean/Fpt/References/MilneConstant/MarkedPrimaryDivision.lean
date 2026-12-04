import Fpt.References.MilneConstant.RestrictedTateSplitting
import Fpt.References.PoonenStoll.Primary
import Fpt.Section03.CharThree.GlobalDescent

/-! On a Selmer line there is at most one nonzero class of order two in Sha.
The constant-curve finiteness input can therefore be tested by dividing a single
explicit torsor in Sha, at finite levels. -/
namespace Fpt.MilneConstant
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer AddCommGroup
noncomputable section
attribute [local instance] Classical.decEq

private theorem finite_primary_iff_single_division_test {S : Type*} [AddCommGroup S]
    [Finite (torsionTwo S)] (x : torsionTwo S) (only : ∀ y : torsionTwo S, y = 0 ∨ y = x) :
    Finite (primaryComponent S 2) ↔
      ((∀ m : ℕ, ∃ d : S, (2 ^ m : ℕ) • d = x.val) → x.val = 0) := by
  constructor
  · intro fin div
    let p : primaryComponent S 2 := ⟨x.val, 1, by rw [pow_one]; exact x.property⟩
    exact congrArg Subtype.val (Fpt.PoonenStoll.twoPrimary_eq_zero_of_divisible p div)
  · intro test
    apply (finite_primary_iff_subsingleton_tate (A := S)).2
    apply (subsingleton_iff_forall_eq 0).2
    intro t
    apply Subtype.ext
    funext n
    change t.val n = 0
    induction n with
    | zero => simpa using tateModule.pow_zsmul_coe t 0
    | succ n ih =>
      have killed : (2 : ℕ) • t.val (n+1) = 0 := by
        exact_mod_cast (tateModule.zsmul_coe_succ t n).trans ih
      let y : torsionTwo S := ⟨t.val (n+1), killed⟩
      rcases only y with h | h
      · exact congrArg Subtype.val h
      · change y.val = 0
        rw [h]
        apply test
        intro m
        refine ⟨t.val (n+1+m), ?_⟩
        have eq : (2 ^ m : ℕ) • t.val (n+1+m) = t.val (n+1) := by
          exact_mod_cast tateModule.pow_zsmul_coe_add t (n+1) m
        exact eq.trans (congrArg Subtype.val h)

variable {k : Type} [Field k] [CharP k 3]
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

/-- The everywhere locally trivial elliptic class of a Selmer element. -/
def selmerShaClass {a b : RatFunc k} {ha : a ≠ 0} (z : selmerGroup a b ha) : shaGroup a b :=
  ⟨forget (geometricCoboundary (shortModel a b)) z.val,
    AddSubgroup.mem_iInf.mpr ((mem_selmerGroup_iff_locally_trivial a b ha z.val).1 z.property)⟩

def selmerShaTwo {a b : RatFunc k} {ha : a ≠ 0} (z : selmerGroup a b ha) :
    torsionTwo (shaGroup a b) := by
  refine ⟨selmerShaClass z, Subtype.ext ?_⟩
  let d := geometricCoboundary (shortModel a b)
  have hr : forget d z.val ∈ (forget d).range := ⟨z.val, rfl⟩
  rw [forget_range d (geometric_doubling a b ha)] at hr
  exact hr

theorem selmerShaTwo_surjective {a b : RatFunc k} (ha : a ≠ 0) :
    Function.Surjective (selmerShaTwo (a := a) (b := b) (ha := ha)) := by
  intro y
  let d := geometricCoboundary (shortModel a b)
  have h : y.val.val ∈ (forget d).range := by
    rw [forget_range d (geometric_doubling a b ha)]
    exact congrArg Subtype.val y.property
  obtain ⟨z, hz⟩ := h
  have mem : z ∈ selmerGroup a b ha := by
    apply (mem_selmerGroup_iff_locally_trivial a b ha z).2
    intro v
    change (fieldLocalisation _ (CompletedPlace.inclusion v)).hOne (forget d z) = 0
    rw [hz]
    exact AddSubgroup.mem_iInf.mp y.val.property v
  exact ⟨⟨z, mem⟩, Subtype.ext (Subtype.ext hz)⟩

private theorem mem_zero_or_generator {G : Type*} [AddCommGroup G]
    (size : Nat.card G = 2) (z : G) (nz : z ≠ 0) (w : G) : w = 0 ∨ w = z := by
  obtain ⟨g, _, unique⟩ := (Nat.card_eq_two_iff' (0 : G)).1 size
  exact (eq_or_ne w 0).imp_right (fun hw => (unique w hw).trans (unique z nz).symm)

private theorem image_of_line {G H : Type*} [AddCommGroup G] [Zero H]
    (size : Nat.card G = 2) (z : G) (nz : z ≠ 0) (f : G → H) (zero : f 0 = 0)
    (onto : Function.Surjective f) (y : H) : y = 0 ∨ y = f z := by
  obtain ⟨w, rfl⟩ := onto y
  exact (mem_zero_or_generator size z nz w).imp
    (fun h => (congrArg f h).trans zero) (congrArg f)

private theorem only_selmerShaTwo {a b : RatFunc k} (ha : a ≠ 0)
    (size : Nat.card (selmerGroup a b ha) = 2) (z : selmerGroup a b ha) (nz : z ≠ 0) :
    ∀ y : torsionTwo (shaGroup a b), y = 0 ∨ y = selmerShaTwo z := by
  let f := selmerShaTwo (a := a) (b := b) (ha := ha)
  have zero : f 0 = 0 :=
    Subtype.ext (Subtype.ext ((forget (geometricCoboundary (shortModel a b))).map_zero))
  exact image_of_line (G := ↥(selmerGroup a b ha)) (H := ↥(torsionTwo (shaGroup a b)))
    size z nz f zero (selmerShaTwo_surjective ha)

/-- A nonzero generator of the Selmer line gives the only possible nonzero
order-two class in Sha. Finiteness is equivalent to the assertion that its
obstruction vanishes if it can be divided in Sha by every power of two. -/
theorem hasPrimaryTateSplitting_iff_selmer_line_division {a b : RatFunc k} (ha : a ≠ 0)
    (size : Nat.card (selmerGroup a b ha) = 2) (z : selmerGroup a b ha) (nz : z ≠ 0) :
    HasPrimaryTateSplitting a b ↔
      ((∀ m : ℕ, ∃ d : shaGroup a b, (2 ^ m : ℕ) • d = selmerShaClass z) →
        selmerShaClass z = 0) := by
  have : Finite (selmerGroup a b ha) := Nat.finite_of_card_ne_zero (size ▸ (by decide : (2 : ℕ) ≠ 0))
  have : Finite (torsionTwo (shaGroup a b)) := Finite.of_surjective _ (selmerShaTwo_surjective ha)
  exact (hasPrimaryTateSplitting_iff a b ha).trans
    (finite_primary_iff_single_division_test (selmerShaTwo z) (only_selmerShaTwo ha size z nz))

/-- A point on the marked quartic kills its branch obstruction. When the
branch class is nonzero it generates the Selmer line, so the entire
two-primary part of Sha vanishes. The point may lie on a coordinate axis. -/
theorem primarySha_trivial_of_quartic_point {a t : RatFunc k} (line : MarkedSelmerLine a t)
    (branch : absoluteBranchClass line.smooth line.twist_ne_zero ≠ 0) {x y : RatFunc k}
    (point : y^2 = t*(a*x^4+x+1)) : Subsingleton (TwistPrimarySha a t) := by
  let ha := mul_ne_zero (pow_ne_zero 2 line.twist_ne_zero) line.smooth
  let z : selmerGroup (t^2*a) (t^3*a) ha :=
    ⟨absoluteBranchClass line.smooth line.twist_ne_zero, line.marked⟩
  have nz : z ≠ 0 := fun h =>
    branch (congrArg Subtype.val h)
  have zero : selmerShaTwo z = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    change forget (geometricCoboundary (shortModel (t^2*a) (t^3*a)))
      (absoluteBranchClass line.smooth line.twist_ne_zero) = 0
    obtain ⟨τ,hτ,⟨r⟩⟩ := exists_branch_data (t := t) line.smooth
    rw [absoluteBranchClass_eq line.smooth line.twist_ne_zero hτ r]
    exact branchClass_forget_eq_zero_of_original line.smooth line.twist_ne_zero hτ r point
  have kill (u : shaGroup (t^2*a) (t^3*a)) (h : (2 : ℕ) • u = 0) : u = 0 := by
    rcases only_selmerShaTwo ha line.card z nz ⟨u,h⟩ with e | e
    · exact congrArg Subtype.val e
    · exact congrArg Subtype.val (e.trans zero)
  apply (subsingleton_iff_forall_eq 0).2
  intro u
  obtain ⟨n, hn⟩ := u.property
  apply Subtype.ext
  change u.val = 0
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    apply ih
    apply kill
    simpa only [← mul_nsmul, pow_succ] using hn

/-- A soluble quartic whose branch generates the Selmer line satisfies the
constant-curve input of the pole theorem. -/
theorem hasPrimaryTateSplitting_of_quartic_point {a t : RatFunc k} (line : MarkedSelmerLine a t)
    (branch : absoluteBranchClass line.smooth line.twist_ne_zero ≠ 0) {x y : RatFunc k}
    (point : y^2 = t*(a*x^4+x+1)) : HasPrimaryTateSplitting (t^2*a) (t^3*a) := by
  have ha := mul_ne_zero (pow_ne_zero 2 line.twist_ne_zero) line.smooth
  have : Finite (selmerGroup (t^2*a) (t^3*a) ha) :=
    Nat.finite_of_card_ne_zero (line.card.trans_ne (by decide))
  have : Subsingleton (TwistPrimarySha a t) := primarySha_trivial_of_quartic_point line branch point
  exact (hasPrimaryTateSplitting_iff _ _ ha).2 inferInstance

/-- In particular, a square twist supplies the rational point with x = 0. -/
theorem primarySha_trivial_of_square_twist {a t : RatFunc k} (line : MarkedSelmerLine a t)
    (branch : absoluteBranchClass line.smooth line.twist_ne_zero ≠ 0) (s : IsSquare t) :
    Subsingleton (TwistPrimarySha a t) := by
  obtain ⟨y,hy⟩ := s
  apply primarySha_trivial_of_quartic_point line branch (x := 0) (y := y)
  simpa [pow_two] using hy.symm

end
end Fpt.MilneConstant
