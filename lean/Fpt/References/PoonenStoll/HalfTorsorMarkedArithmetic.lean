import Fpt.References.PoonenStoll.HalfTorsorMarked
import Fpt.References.PoonenStoll.HalfTorsorCupRestriction
import Fpt.References.PoonenStoll.ShortTorsorCoordinates
import Fpt.References.MilneCasselsTate.KummerObstruction
import Fpt.References.MilneCasselsTate.LocalHalfBrauerSum

/-! The marked local cups of an ambient half come from one global scalar class. -/

namespace Fpt.MilneDuality
open Fpt.CharThree Fpt.CompletedPlace Fpt.EllipticGalois Fpt.Kummer
open Fpt.PoonenStoll Fpt.PoonenStoll.HomogeneousSpace
open scoped DirectSum
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

private theorem exists_local_half_point {G A : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [DistribMulAction G A]
    [ContinuousSMul G A] (twice : Function.Surjective (nsmulAddMonoidHom (α := A) 2))
    (z : cocycles G A)
    (killed : (2 : ℕ) • QuotientAddGroup.mk' (coboundary G A).range z = 0)
    (outside : Prop) (zero : outside → QuotientAddGroup.mk' (coboundary G A).range z = 0) :
    ∃ Q, Divisor.IsFixedPoint (show cocycles G A from (2 : ℕ) • z) ((2 : ℕ) • Q) ∧
      (outside → Divisor.IsFixedPoint z Q) := by
  by_cases h : outside
  · obtain ⟨Q, hQ⟩ := (Divisor.class_zero_iff_fixed_point z).mp (zero h)
    refine ⟨Q, ?_, fun _ => hQ⟩
    intro g
    change (2 : ℕ) • z.val g + g • ((2 : ℕ) • Q) = (2 : ℕ) • Q
    rw [smul_comm g (2 : ℕ), ← nsmul_add, hQ g]
  · have zeroDouble : QuotientAddGroup.mk' (coboundary G A).range ((2 : ℕ) • z) = 0 :=
      (map_nsmul (QuotientAddGroup.mk' (coboundary G A).range) 2 z).trans killed
    obtain ⟨P, hP⟩ := (Divisor.class_zero_iff_fixed_point ((2 : ℕ) • z)).mp zeroDouble
    obtain ⟨Q, hQ⟩ := twice P
    exact ⟨Q, (show (2 : ℕ) • Q = P from hQ).symm ▸ hP, fun ho => (h ho).elim⟩

section LocalPoint
variable {G A : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
  [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [IsTopologicalAddGroup A] [DistribMulAction G A]
  [ContinuousSMul G A] (z : cocycles G A) (Q : A)
  (fixed : Divisor.IsFixedPoint (show cocycles G A from (2 : ℕ) • z) ((2 : ℕ) • Q))

private def chosenHalfClass : HOneTwo (coboundary G A) :=
  QuotientAddGroup.mk' _ (Divisor.localHalfCocycle z fixed (Q := Q) rfl)

private theorem forget_chosenHalfClass :
    forget (coboundary G A) (chosenHalfClass z Q fixed) =
      QuotientAddGroup.mk' (coboundary G A).range z :=
  Divisor.forget_localHalfCocycle z fixed (Q := Q) rfl

omit [ContinuousMul G] [DiscreteTopology A] in
private theorem chosenHalfClass_zero (hQ : Divisor.IsFixedPoint z Q) :
    chosenHalfClass z Q fixed = 0 := by
  have zero : Divisor.localHalfCocycle z fixed (Q := Q) rfl = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change z.val g + (g • Q - Q) = 0
    rw [← add_sub_assoc, hQ g, sub_self]
  rw [chosenHalfClass, zero, map_zero]

end LocalPoint

private theorem cup_zero_of_left_zero {A B C : Type*}
    [AddZeroClass A] [AddZeroClass B] [AddCommMonoid C] (pairing : A →+ B →+ C)
    {a : A} (ha : a = 0) (b : B) : pairing a b = 0 := by
  subst a
  exact DFunLike.congr_fun (map_zero pairing) b

private theorem finite_cup_family_apply {I : Type*} [DecidableEq I]
    {D : I → Type*} [∀ i, AddCommGroup (D i)] (S : Finset I) (cup : ∀ i, D i)
    (zero : ∀ i ∉ S, cup i = 0) (p : I) :
    (∑ q : S, DirectSum.of D q.val (cup q.val)) p = cup p := by
  rw [DirectSum.sum_apply]
  by_cases hp : p ∈ S
  · rw [Finset.sum_eq_single_of_mem ⟨p,hp⟩ (Finset.mem_univ _), DirectSum.of_eq_same]
    intro q _ hq
    exact DirectSum.of_eq_of_ne _ _ _ (fun h => hq (Subtype.ext h.symm))
  · rw [zero p hp]
    exact Finset.sum_eq_zero fun q _ => DirectSum.of_eq_of_ne _ _ _
      (fun h => hp (h.symm ▸ q.property))

variable {k : Type} [Field k] [CharP k 3] [Finite k] (a b : RatFunc k)
local notation "E" => shortModel a b
local notation "K" => RatFunc k
local notation "Ks" => SeparableClosure K
local notation "A" => Points (shortModel a b) (SeparableClosure (RatFunc k))
local notation "Γ" => Gal(SeparableClosure (RatFunc k)/RatFunc k)
local notation "δ" => geometricCoboundary E
local notation "R" => BrauerReciprocity.normalizedReciprocity k
private local instance placeChar (p : Place k) : CharP (FieldAt p) 3 :=
  charP_of_injective_ringHom (inclusion p).injective 3

omit [Finite k] in
private theorem exists_local_marked_half (ha : a ≠ 0) (x : shaGroup a b) (y : HOne δ)
    (hy : (2 : ℕ) • y = x.val) (z : cocycles Γ A)
    (hz : QuotientAddGroup.mk' (δ).range z = y)
    (S : Finset (Place k)) (outside : ∀ p ∉ S, allLocalizations a b y p = 0) (p : Place k) :
    let zL := Divisor.localPointCocycle a b z p
    let twiceZ : cocycles (Gal(SeparableClosure (FieldAt p)/FieldAt p))
      (Points ((E).map (inclusion p)) (SeparableClosure (FieldAt p))) := (2 : ℕ) • zL
    ∃ Q : Points ((E).map (inclusion p)) (SeparableClosure (FieldAt p)),
      Divisor.IsFixedPoint twiceZ ((2 : ℕ) • Q) ∧ (p ∉ S → Divisor.IsFixedPoint zL Q) := by
  let zL := Divisor.localPointCocycle a b z p
  have localZero : allLocalizations a b x.val = 0 :=
    (show x.val ∈ (allLocalizations a b).ker from (ker_allLocalizations a b).symm ▸ x.property)
  have localDouble : (2 : ℕ) • allLocalizations a b y = 0 :=
    (map_nsmul (allLocalizations a b) 2 y).symm.trans
      ((congrArg (allLocalizations a b) hy).trans localZero)
  have nonzero : (inclusion p) a ≠ 0 := fun h =>
    ha ((inclusion p).injective (h.trans ((inclusion p).map_zero).symm))
  have localTwice : Function.Surjective (nsmulAddMonoidHom
      (α := Points ((E).map (inclusion p)) (SeparableClosure (FieldAt p))) 2) :=
    (shortModel_map (inclusion p) a b).symm ▸
      geometric_doubling ((inclusion p) a) ((inclusion p) b) nonzero
  have localRep := congrArg (fun s : HOne δ => allLocalizations a b s p) hz
  refine exists_local_half_point localTwice zL ?_ (p ∉ S) ?_
  · exact (congrArg (fun s => (2 : ℕ) • s) localRep).trans (congrFun localDouble p)
  · intro hp
    exact localRep.trans (outside p hp)

/-- Local cups against the specified two-torsion multiple are restrictions
of a single global class. -/
theorem exists_global_marked_cups (ha : a ≠ 0) (x : shaGroup a b) (y : HOne δ)
    (m : ℕ) (t : selmerGroup a b ha) (hy : (2 : ℕ) • y = x.val)
    (marked : forget δ t.val = (2^m : ℕ) • ((2 : ℕ) • y))
    (S : Finset (Place k)) (outside : ∀ p ∉ S, allLocalizations a b y p = 0) :
    ∃ (c : ∀ p : Place k, localH a b p) (u : Brauer.Group K),
      (∀ p, forget (geometricCoboundary ((E).map (inclusion p))) (c p) =
        allLocalizations a b y p) ∧ (R).localize u = halfCupFamily a b ha t S c := by
  let _ : (E).IsElliptic := shortModel_elliptic ha
  let twice := geometric_doubling a b ha
  let t' : HOneTwo δ := t.val
  let w : torsionTwo (cocycles Γ A) := Quotient.out t'
  have hw : QuotientAddGroup.mk' (boundaryTwo δ).range w = t' := Quotient.out_eq t'
  have power : (2^(m+1) : ℕ) = (2^m : ℕ) * 2 := pow_succ 2 m
  have mark : QuotientAddGroup.mk' (δ).range w.val = (2^(m+1) : ℕ) • y := calc
    _ = forget δ (QuotientAddGroup.mk' (boundaryTwo δ).range w) := (forget_mk δ w).symm
    _ = forget δ t' := congrArg (forget δ) hw
    _ = _ := marked.trans ((mul_smul (2^m : ℕ) (2 : ℕ) y).symm.trans
      (congrArg (fun n : ℕ => n • y) power.symm))
  have onto : Function.Surjective (nsmulAddMonoidHom (α := A) (2^(m+1))) :=
    MilneCasselsTate.twoPow_surjective twice (m+1)
  let align := @Divisor.exists_cocycle_of_multiple Γ A inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance (2^(m+1)) onto y w.val mark
  let z := align.choose
  have hz := align.choose_spec.1
  have hmark := align.choose_spec.2
  have hwz : (2^m : ℕ) • ((2 : ℕ) • z) = w.val :=
    (mul_smul (2^m : ℕ) (2 : ℕ) z).symm.trans
      ((congrArg (fun n : ℕ => n • z) power.symm).trans hmark)
  let lift := exists_marked_scalar_differential («K» := RatFunc k) E z w (2^m) hwz twice
    (shortTorsorCoordinates a b ha z)
  let f := lift.choose
  let u := lift.choose_spec.choose
  have hu := lift.choose_spec.choose_spec.1
  have ratio := lift.choose_spec.choose_spec.2
  let zL (p : Place k) := Divisor.localPointCocycle a b z p
  let localPoint := exists_local_marked_half a b ha x y hy z hz S outside
  let Q (p : Place k) := (localPoint p).choose
  let fixed (p : Place k) := (localPoint p).choose_spec.1
  let c (p : Place k) : localH a b p := chosenHalfClass (zL p) (Q p) (fixed p)
  let v : Brauer.Group K := QuotientAddGroup.mk' _ u
  refine ⟨c, v, ?_, ?_⟩
  · intro p
    exact (forget_chosenHalfClass (zL p) (Q p) (fixed p)).trans
      (congrArg (fun s : HOne δ => allLocalizations a b s p) hz)
  · have cup (p : Place k) : Brauer.restriction (inclusion p) v =
        MilneTate.ellipticBrauerCup ((E).map (inclusion p)) (c p) (localization a b p t.val) := by
      have comparison := EllipticFunction.ellipticBrauerCup_eq_restriction_of_scalar_differential
        («K» := RatFunc k) (L := FieldAt p) E (inclusion p) z w f u hu ratio
        (fixed p) (P := (2 : ℕ) • Q p) (Q := Q p) rfl
      exact comparison.symm.trans (congrArg (fun s : globalH a b =>
        MilneTate.ellipticBrauerCup ((E).map (inclusion p)) (c p) (localization a b p s)) hw)
    have off (p : Place k) (hp : p ∉ S) : c p = 0 :=
      chosenHalfClass_zero (zL p) (Q p) (fixed p) ((localPoint p).choose_spec.2 hp)
    let localCup (p : Place k) :=
      MilneTate.ellipticBrauerCup ((E).map (inclusion p)) (c p) (localization a b p t.val)
    have offCup (p : Place k) (hp : p ∉ S) : localCup p = 0 :=
      cup_zero_of_left_zero (MilneTate.ellipticBrauerCup ((E).map (inclusion p)))
        (off p hp) (localization a b p t.val)
    exact DFinsupp.ext fun p => ((R).localize_apply v p).trans
      ((cup p).trans (finite_cup_family_apply S localCup offCup p).symm)

end
end Fpt.MilneDuality
