import Fpt.References.MilneCasselsTate
import Fpt.References.MilneCasselsTate.LocalHalfBrauerSum
import Fpt.References.MilneCasselsTate.LocalHalfSum
import Fpt.References.MilneCasselsTate.MarkedGeneratorHalving
import Fpt.References.MilneCasselsTate.RankOneHalving
import Fpt.References.MilneCasselsTate.RelaxedImage
import Fpt.References.MilneCasselsTate.RelaxedImageOneException
import Fpt.References.MilneCasselsTate.SingleDivision
import Fpt.References.MilneCasselsTate.RankOneRelaxedOrderExists
import Fpt.References.BrauerReciprocity.FunctionFieldHasse
import Fpt.References.PoonenStoll.HalfTorsorMarkedArithmetic

/-! The characteristic-three descent uses the local obstruction to halving
evaluated on the unique nonzero two-Selmer class. -/
namespace Fpt.MilneDuality
open Fpt.CharThree Fpt.CompletedPlace Fpt.EllipticGalois Fpt.Kummer Fpt.MilneCasselsTate
open Fpt.PoonenStoll.HomogeneousSpace (QModZ)
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
variable {k : Type} [Field k] [CharP k 3] [Finite k] (a b : RatFunc k)
local notation "δ" => geometricCoboundary (shortModel a b)
private local instance placeChar (p : Place k) : CharP (FieldAt p) 3 :=
  charP_of_injective_ringHom (inclusion p).injective 3

/-- The two-primary Sha class obtained by forgetting a two-Selmer lift. -/
def twoSelmerTorsor (ha : a ≠ 0) (t : selmerGroup a b ha) : primarySha a b := by
  have localZero : forget δ t.val ∈ shaGroup a b :=
    AddSubgroup.mem_iInf.mpr ((mem_selmerGroup_iff_locally_trivial a b ha t.val).mp t.property)
  let x : shaGroup a b := ⟨_, localZero⟩
  have killed : forget δ t.val ∈ (forget δ).range := ⟨_, rfl⟩
  rw [forget_range δ (geometric_doubling a b ha)] at killed
  exact ⟨x, 1, by simpa only [pow_one] using (Subtype.ext killed : (2 : ℕ) • x = 0)⟩

private abbrev localForget (p : Place k) :=
  forget (geometricCoboundary ((shortModel a b).map (inclusion p)))

/-- The value of the local Tate pairing on a Weil–Châtelet class killed by
two and the localization of a global Selmer class. -/
def localSelmerValue (ha : a ≠ 0) (t : selmerGroup a b ha) (p : Place k)
    (v : (localForget a b p).range) : ZMod 2 :=
  finiteTatePairing a b p (Classical.choose v.property) (localization a b p t.val)

theorem localSelmerValue_eq (ha : a ≠ 0) (t : selmerGroup a b ha) (p : Place k)
    (v : (localForget a b p).range) (c : localH a b p) (hc : localForget a b p c = v.val) :
    localSelmerValue a b ha t p v = finiteTatePairing a b p c (localization a b p t.val) := by
  let w : localH a b p := Classical.choose v.property
  have hw : localForget a b p w = v.val := Classical.choose_spec v.property
  have diff : w - c ∈ localKummer a b p := by
    change localForget a b p (w - c) = 0
    exact (map_sub (localForget a b p) w c).trans (sub_eq_zero.mpr (hw.trans hc.symm))
  have ht : t.val ∈ Selmer.group (localization a b) (localKummer a b) := by
    exact (selmer_eq a b ha).symm ▸
      (show t.val ∈ AddSubgroup.toZModSubmodule 2 (selmerGroup a b ha) from t.property)
  let : (shortModel a b).IsElliptic := shortModel_elliptic ha
  let u := localization a b p t.val
  have hu : u ∈ localKummer a b p :=
    (Selmer.mem_group (loc := localization a b) (W := localKummer a b)).mp ht p
  have h : finiteTatePairing a b p (w - c) u = 0 :=
    ((tateSystem k).self_orthogonal p ((shortModel a b).map (inclusion p)) inferInstance (w-c)).mpr diff u hu
  change finiteTatePairing a b p w u = finiteTatePairing a b p c u
  exact sub_eq_zero.mp ((DFunLike.congr_fun (map_sub (finiteTatePairing a b p) w c) u).symm.trans h)

/-- The finite-set comparison for the localizations of an ambient half. -/
def RankOneComparisonAt (ha : a ≠ 0) (t : selmerGroup a b ha) (y : HOne δ) : Prop :=
    ∃ (S : Finset (Place k)) (c : ∀ p : Place k, localH a b p),
      (∀ p, localForget a b p (c p) = allLocalizations a b y p) ∧
      (∀ p ∉ S, allLocalizations a b y p = 0) ∧
      Nat.card (∀ p : S, localH a b p) =
        Nat.card (Selmer.relaxedImage (localization a b) (localKummer a b) S) ^ 2 ∧
      ∑ p : S, localSelmerValue a b ha t p ((localForget a b p).rangeRestrict (c p)) = 0

/-- The sum in the rank-one comparison is independent of the ambient half,
the finite set containing its support, and its local Kummer representatives. -/
theorem localSelmerValueSum_eq_of_halves (ha : a ≠ 0) (t : selmerGroup a b ha) (y z : HOne δ)
    (halves : (2 : ℕ) • y = (2 : ℕ) • z) (S T : Finset (Place k))
    (support_y : ∀ p ∉ S, allLocalizations a b y p = 0)
    (support_z : ∀ p ∉ T, allLocalizations a b z p = 0)
    (c d : ∀ p : Place k, localH a b p)
    (hc : ∀ p, localForget a b p (c p) = allLocalizations a b y p)
    (hd : ∀ p, localForget a b p (d p) = allLocalizations a b z p) :
    (∑ p : S, localSelmerValue a b ha t p ((localForget a b p).rangeRestrict (c p))) =
      ∑ p : T, localSelmerValue a b ha t p ((localForget a b p).rangeRestrict (d p)) := by
  calc
    _ = ∑ p : S, finiteTatePairing a b p (c p) (localization a b p t.val) :=
      Finset.sum_congr rfl fun p _ => localSelmerValue_eq a b ha t p _ (c p) rfl
    _ = ∑ p : T, finiteTatePairing a b p (d p) (localization a b p t.val) :=
      localHalfSum_eq_of_halves a b ha t y z halves S T support_y support_z c d hc hd
    _ = _ := Finset.sum_congr rfl fun p _ => (localSelmerValue_eq a b ha t p _ (d p) rfl).symm

/-- The exact sum in the rank-one comparison, in the normalization of
the homogeneous-space invariant, is the total of the local Brauer cups. -/
theorem halfClass_localSelmerValueSum (ha : a ≠ 0) (t : selmerGroup a b ha)
    (S : Finset (Place k)) (c : ∀ p : Place k, localH a b p) :
    MilneTate.halfClass (∑ p : S, localSelmerValue a b ha t p ((localForget a b p).rangeRestrict (c p))) =
      (BrauerReciprocity.normalizedReciprocity k).total (halfCupFamily a b ha t S c) := by
  have eq : (∑ p : S, localSelmerValue a b ha t p ((localForget a b p).rangeRestrict (c p))) =
      ∑ p : S, finiteTatePairing a b p (c p) (localization a b p t.val) :=
    Finset.sum_congr rfl fun p _ => localSelmerValue_eq a b ha t p _ (c p) rfl
  exact (congrArg MilneTate.halfClass eq).trans (halfClass_localHalfSum a b ha t S c)

private abbrev localHalfCup (ha : a ≠ 0) (t : selmerGroup a b ha) (p : Place k)
    (c : localH a b p) :=
  MilneTate.ellipticBrauerCup ((shortModel a b).map (inclusion p)) c (localization a b p t.val)

/-- When the Selmer generator localizes to zero away from one place on
the finite set, vanishing of the normalized sum is equivalent to vanishing
of the elliptic two-Weil cup at that place. -/
theorem localSelmerValueSum_zero_iff_single_cup (ha : a ≠ 0) (t : selmerGroup a b ha)
    (S : Finset (Place k)) (p : Place k) (hp : p ∈ S) (c : ∀ q : Place k, localH a b q)
    (zero : ∀ q ∈ S, q ≠ p → localization a b q t.val = 0) :
    (∑ q : S, localSelmerValue a b ha t q ((localForget a b q).rangeRestrict (c q))) = 0 ↔
      localHalfCup a b ha t p (c p) = 0 := by
  let r (q : Place k) := localSelmerValue a b ha t q ((localForget a b q).rangeRestrict (c q))
  have oneTerm : (∑ q : S, r q) = r p := by
    let i : S := ⟨p, hp⟩
    refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_
    intro j _ hj
    have hjp : (j : Place k) ≠ p := fun h => hj (Subtype.ext h)
    change localSelmerValue a b ha t j ((localForget a b j).rangeRestrict (c j)) = 0
    rw [localSelmerValue_eq a b ha t j _ (c j) rfl, zero j j.property hjp, map_zero]
  let invariant := (BrauerReciprocity.normalizedReciprocity k).invariant p
  have inj : Function.Injective invariant := by
    rw [show invariant = (MilneTate.BrauerLocal.placeInvariant p).toAddMonoidHom from
      BrauerReciprocity.normalizedReciprocity_invariant p]
    exact (MilneTate.BrauerLocal.placeInvariant p).injective
  have normalized : MilneTate.halfClass (r p) = invariant (localHalfCup a b ha t p (c p)) :=
    (congrArg MilneTate.halfClass (localSelmerValue_eq a b ha t p _ (c p) rfl)).trans
      (halfClass_tateSystem_pairing p ((shortModel a b).map (inclusion p)) (c p) (localization a b p t.val))
  change (∑ q : S, r q) = 0 ↔ _
  rw [oneTerm]
  constructor
  · intro h
    exact inj (normalized.symm.trans ((congrArg MilneTate.halfClass h).trans
      ((map_zero MilneTate.halfClass).trans (map_zero invariant).symm)))
  · intro h
    exact MilneTate.halfClass_injective (normalized.trans ((congrArg invariant h).trans
      ((map_zero invariant).trans (map_zero MilneTate.halfClass).symm)))

/-- The square-root order and the full comparison follow from the
singleton orders and the cup at the distinguished place. -/
theorem rankOneComparisonAt_of_single_cup (ha : a ≠ 0)
    (size : Nat.card (selmerGroup a b ha) = 2) (t : selmerGroup a b ha) (ht : t ≠ 0)
    (y : HOne δ) (S : Finset (Place k)) (p : Place k) (hp : p ∈ S)
    (support : ∀ q ∉ S, allLocalizations a b y q = 0)
    (zero : ∀ q ∈ S, q ≠ p → localization a b q t.val = 0)
    (orders : ∀ q ∈ S, Nat.card (localH a b q) =
      Nat.card (Selmer.onePlaceImage (localization a b) (localKummer a b) q) ^ 2)
    (c : ∀ q : Place k, localH a b q)
    (hc : ∀ q, localForget a b q (c q) = allLocalizations a b y q)
    (cup_zero : localHalfCup a b ha t p (c p) = 0) : RankOneComparisonAt a b ha t y :=
  ⟨S, c, hc, support, relaxedImage_card_square_of_generator_zero_away a b ha S p size t ht zero orders,
    (localSelmerValueSum_zero_iff_single_cup a b ha t S p hp c zero).mpr cup_zero⟩

/-- If the Selmer generator vanishes on the support of an ambient half,
the local sum vanishes term by term. The order calculation then needs
only the one-place relaxed images. -/
theorem rankOneComparisonAt_of_support (ha : a ≠ 0)
    (size : Nat.card (selmerGroup a b ha) = 2) (t : selmerGroup a b ha) (ht : t ≠ 0)
    (x : shaGroup a b) {y : HOne δ} (hy : (2 : ℕ) • y = x.val) (S : Finset (Place k))
    (support : ∀ p ∉ S, allLocalizations a b y p = 0)
    (zero : ∀ p ∈ S, localization a b p t.val = 0)
    (orders : ∀ p ∈ S, Nat.card (localH a b p) =
      Nat.card (Selmer.onePlaceImage (localization a b) (localKummer a b) p) ^ 2) :
    RankOneComparisonAt a b ha t y := by
  obtain ⟨c,hc⟩ := exists_local_half_representatives a b ha x (y := y) hy
  refine ⟨S,c,hc,support,relaxedImage_card_square_of_generator_zero a b ha S size t ht zero orders,?_⟩
  apply Finset.sum_eq_zero
  intro p _
  rw [localSelmerValue_eq a b ha t p _ (c p) rfl, zero p p.property, map_zero]

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The rank-one arithmetic input. If the homogeneous-space invariant on
the Selmer generator vanishes, there is an ambient Weil–Châtelet half with
the indicated finite local comparison. -/
theorem rankOne_local_comparison (ha : a ≠ 0)
    (size : Nat.card (selmerGroup a b ha) = 2) (x : primarySha a b)
    (t : selmerGroup a b ha) (ht : t ≠ 0)
    (orthogonal : invariantRow a b ha x.val (twoSelmerTorsor a b ha t).val = 0) :
    ∃ y : HOne δ, (2 : ℕ) • y = x.val.val ∧ RankOneComparisonAt a b ha t y := by
  by_cases hx : x = 0
  · subst x
    have hy : (2 : ℕ) • (0 : HOne δ) = 0 := nsmul_zero 2
    refine ⟨0, hy, rankOneComparisonAt_of_support a b ha size t ht 0 hy ∅ ?_ ?_ ?_⟩
    · intro p _
      exact congrFun (map_zero (allLocalizations a b)) p
    · simp
    · simp
  obtain ⟨m, t', ht', hm⟩ := exists_selmer_last_multiple a b ha x hx
  obtain ⟨v, _, unique⟩ := (Nat.card_eq_two_iff' (0 : selmerGroup a b ha)).mp size
  have same : t' = t := (unique t' ht').trans (unique t ht).symm
  have mark : forget δ t.val = (2^m : ℕ) • x.val.val :=
    (congrArg (fun z : selmerGroup a b ha => forget δ z.val) same.symm).trans hm
  obtain ⟨y,U,hy,hU⟩ := exists_supported_primary_half a b ha (by
    intro L _ _ _ _ _ E _ _ _
    exact BrauerReciprocity.cyclicStageHasseNorm k L E) x
  obtain ⟨S, hS, card⟩ := exists_rankOne_relaxedImage_card_square a b ha size t ht U
  have outside (p) (hp : p ∉ S) := hU p (fun h => hp (hS h))
  have aligned := mark.trans (congrArg (fun z : HOne δ => (2^m : ℕ) • z) hy.symm)
  obtain ⟨c,u,hc,global⟩ := exists_global_marked_cups a b ha x.val y m t hy aligned S outside
  refine ⟨y,hy,S,c,hc,outside,card,?_⟩
  calc
    _ = ∑ p : S, finiteTatePairing a b p (c p) (localization a b p t.val) :=
      Finset.sum_congr rfl fun p _ => localSelmerValue_eq a b ha t p _ (c p) rfl
    _ = 0 := (localHalfSum_zero_iff_global_cup a b ha t S c).mpr ⟨u,global⟩

private theorem sha_half_of_comparisonAt (ha : a ≠ 0) (size : Nat.card (selmerGroup a b ha) = 2)
    (t : selmerGroup a b ha) (ht : t ≠ 0) (x : shaGroup a b) {y : HOne δ}
    (hy : (2 : ℕ) • y = x.val) (comparison : RankOneComparisonAt a b ha t y) :
    ∃ z : shaGroup a b, (2 : ℕ) • z = x := by
  obtain ⟨S, c, hc, good, order, total⟩ := comparison
  have localGood (p : Place k) (hp : p ∉ S) : c p ∈ localKummer a b p := by
    change localForget a b p (c p) = 0
    exact (hc p).trans (good p hp)
  apply (sha_has_half_iff_generator_sum a b ha x (y := y) hy c hc S localGood order size t ht).mpr
  calc
    _ = ∑ p : S, localSelmerValue a b ha t p ((localForget a b p).rangeRestrict (c p)) :=
      Finset.sum_congr rfl fun p _ =>
        (localSelmerValue_eq a b ha t p ((localForget a b p).rangeRestrict (c p)) (c p) rfl).symm
    _ = 0 := total

private theorem nonzero_of_order_two {A : Type*} [Zero A] (size : Nat.card A = 2) :
    ∃ t : A, t ≠ 0 :=
  ((Nat.card_eq_two_iff' (0 : A)).mp size).exists

private def primaryInvariantRow (ha : a ≠ 0) (x : primarySha a b) : primarySha a b →+ QModZ :=
  (invariantRow a b ha x.val).comp (primarySha a b).subtype

private theorem half_of_rankOne_orthogonality (ha : a ≠ 0) (size : Nat.card (selmerGroup a b ha) = 2)
    (x : primarySha a b) (orthogonal : ∀ u, primaryInvariantRow a b ha x u = 0) :
    ∃ z : shaGroup a b, (2 : ℕ) • z = x.val := by
  obtain ⟨t, ht⟩ := nonzero_of_order_two (A := selmerGroup a b ha) size
  have zero : invariantRow a b ha x.val (twoSelmerTorsor a b ha t).val = 0 :=
    orthogonal (twoSelmerTorsor a b ha t)
  obtain ⟨y, hy, comparison⟩ := rankOne_local_comparison a b ha size x t ht zero
  exact sha_half_of_comparisonAt a b ha size t ht x.val (y := y) hy comparison

/-- The diagonal identity and a single local comparison suffice for a Selmer line. -/
theorem trivial_primary_of_rankOne_comparison (ha : a ≠ 0) [Finite (primarySha a b)]
    (size : Nat.card (selmerGroup a b ha) = 2) : Subsingleton (primarySha a b) :=
  primary_trivial_of_single_division (A := shaGroup a b) (primaryInvariantRow a b ha)
    (fun x => invariantRow_self a b ha x.val) (half_of_rankOne_orthogonality a b ha size)
    (small_two_of_selmer_line a b ha size)

end
end Fpt.MilneDuality
