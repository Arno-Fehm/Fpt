import Fpt.References.MilneCasselsTate.CyclicNormDivision
import Fpt.References.MilneCasselsTate.LocalSupport
import Fpt.References.MilneCasselsTate.RankOneHalving
import Fpt.References.MilneCasselsTate.LocalHalfBrauerSum
import Fpt.References.MilneCasselsTate.SingleDivision
import Fpt.References.MilneConstant.MarkedPrimaryDivision

/-! For a Selmer line it suffices to compare the local cups for the
last nonzero two-power multiple of a generator of primary Sha. -/
namespace Fpt.MilneDuality
open Fpt.CharThree Fpt.CompletedPlace Fpt.EllipticGalois Fpt.Kummer Fpt.MilneCasselsTate Fpt.PoonenStoll
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [CharP k 3] [Finite k] (a b : RatFunc k)
local notation "δ" => geometricCoboundary (shortModel a b)
private local instance placeChar (p : Place k) : CharP (FieldAt p) 3 :=
  charP_of_injective_ringHom (inclusion p).injective 3

private theorem last_nonzero_multiple {A : Type*} [AddCommGroup A] (x : A) (hx : x ≠ 0)
    {n : ℕ} (h : (2^n : ℕ) • x = 0) :
    ∃ m : ℕ, (2^m : ℕ) • x ≠ 0 ∧ (2 : ℕ) • ((2^m : ℕ) • x) = 0 := by
  induction n with
  | zero => exact (hx (by simpa using h)).elim
  | succ n ih =>
    by_cases hz : (2^n : ℕ) • x = 0
    · exact ih hz
    · exact ⟨n, hz, by simpa only [← mul_nsmul, pow_succ] using h⟩

private theorem lift_last_multiple {A B : Type*} [AddCommGroup A] [Zero B]
    (f : B → torsionTwo A) (hf : Function.Surjective f) (h0 : (f 0).val = 0)
    (x : AddCommGroup.primaryComponent A 2) (hx : x ≠ 0) :
    ∃ (m : ℕ) (t : B), t ≠ 0 ∧ (f t).val = (2^m : ℕ) • x.val := by
  obtain ⟨n, hn⟩ := x.property
  obtain ⟨m, hm, kill⟩ := last_nonzero_multiple x.val (fun h => hx (Subtype.ext h)) hn
  obtain ⟨t,ht⟩ := hf ⟨_,kill⟩
  have eq := congrArg Subtype.val ht
  refine ⟨m,t,?_,eq⟩
  rintro rfl
  exact hm (eq.symm.trans h0)

theorem exists_selmer_last_multiple (ha : a ≠ 0) (x : primarySha a b) (hx : x ≠ 0) :
    ∃ (m : ℕ) (t : selmerGroup a b ha), t ≠ 0 ∧
      forget δ t.val = (2^m : ℕ) • x.val.val := by
  let f := MilneConstant.selmerShaTwo (a := a) (b := b) (ha := ha)
  have h0 : (f 0).val = 0 := Subtype.ext (map_zero (forget δ))
  obtain ⟨m,t,ht,eq⟩ := lift_last_multiple f (MilneConstant.selmerShaTwo_surjective ha) h0 x hx
  exact ⟨m,t,ht,congrArg (fun z : shaGroup a b => z.val) eq⟩

private theorem primary_half_killed {A : Type*} [AddCommGroup A] (B : AddSubgroup A)
    (x : AddCommGroup.primaryComponent B 2) {y : A} (hy : (2 : ℕ) • y = x.val.val) :
    ∃ n : ℕ, (2^n : ℕ) • y = 0 := by
  obtain ⟨n,hn⟩ := x.property
  exact ⟨n+1, by rw [pow_succ', mul_nsmul, hy]; exact congrArg Subtype.val hn⟩

theorem exists_supported_primary_half (ha : a ≠ 0) (norms : FunctionFieldCyclicNorms k)
    (x : primarySha a b) :
    ∃ (y : HOne δ) (U : Finset (Place k)), (2 : ℕ) • y = x.val.val ∧
      ∀ p ∉ U, allLocalizations a b y p = 0 := by
  obtain ⟨y,hy⟩ := sha_divisible_by_two_of_cyclic_hasse_norms norms a b ha x.val
  obtain ⟨n, killed⟩ := primary_half_killed (shaGroup a b) x hy
  let finite := finite_localSupport_of_pow_two a b ha n y killed
  refine ⟨y,finite.toFinset,hy,?_⟩
  intro p outside
  by_contra h
  exact outside (finite.mem_toFinset.mpr h)

/-- Only the cup for a nonzero order-two multiple of the class being halved
enters this criterion. The two arithmetic inputs can be proved independently:
the order after enlarging a finite set and the global scalar giving its cups. -/
theorem primary_trivial_of_marked_cups (ha : a ≠ 0) [Finite (primarySha a b)]
    (rank : Nat.card (selmerGroup a b ha) = 2)
    (norms : FunctionFieldCyclicNorms k)
    (order : ∀ U : Finset (Place k), ∃ S : Finset (Place k), U ⊆ S ∧
      Nat.card (∀ p : S, localH a b p) =
        Nat.card (Selmer.relaxedImage (localization a b) (localKummer a b) S) ^ 2)
    (cups : ∀ (x : shaGroup a b) (y : HOne δ) (m : ℕ) (t : selmerGroup a b ha),
      (2 : ℕ) • y = x.val →
      forget δ t.val = (2^m : ℕ) • ((2 : ℕ) • y) →
      ∀ S : Finset (Place k), (∀ p ∉ S, allLocalizations a b y p = 0) →
      ∃ (c : ∀ p : Place k, localH a b p) (u : Brauer.Group (RatFunc k)),
        (∀ p, forget (geometricCoboundary ((shortModel a b).map (inclusion p))) (c p) =
          allLocalizations a b y p) ∧
        (BrauerReciprocity.normalizedReciprocity k).localize u = halfCupFamily a b ha t S c) :
    Subsingleton (primarySha a b) := by
  apply primary_trivial_of_generator_half _ (small_two_of_selmer_line a b ha rank)
  intro x hx _
  obtain ⟨m, t, ht, hm⟩ := exists_selmer_last_multiple a b ha x hx
  obtain ⟨y,U,hy,hU⟩ := exists_supported_primary_half a b ha norms x
  obtain ⟨S, hS, card⟩ := order U
  have outside (p) (hp : p ∉ S) : allLocalizations a b y p = 0 := by
    exact hU p (fun h => hp (hS h))
  obtain ⟨c,u,hc,global⟩ := cups x.val y m t hy (by rw [hy]; exact hm) S outside
  have good (p) (hp : p ∉ S) : c p ∈ localKummer a b p := (hc p).trans (outside p hp)
  exact (sha_has_half_iff_generator_sum a b ha x.val hy c hc S good card rank t ht).mpr
    ((localHalfSum_zero_iff_global_cup a b ha t S c).mpr ⟨u,global⟩)

end
end Fpt.MilneDuality
