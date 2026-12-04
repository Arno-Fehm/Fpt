import Fpt.References.MilneCasselsTate.LocalTateHalving

/-! The sum of local Tate values on an ambient half depends only on its
double and the Selmer test class. Changing the half adds the restrictions
of a single global two-torsion cocycle, whose sum vanishes by reciprocity. -/
namespace Fpt.MilneDuality
open Fpt.CharThree Fpt.CompletedPlace Fpt.EllipticGalois Fpt.Kummer
noncomputable section
attribute [local instance] Classical.decEq

private theorem sum_eq_of_difference {I D : Type*} [DecidableEq I] [AddCommGroup D]
    (S T V : Finset I) (f g h : I → D)
    (fzero : ∀ i ∉ S, f i = 0) (gzero : ∀ i ∉ T, g i = 0)
    (hzero : ∀ i ∉ V, h i = 0) (diff : ∀ i, f i - g i = h i)
    (sumZero : ∑ i ∈ V, h i = 0) : ∑ i ∈ S, f i = ∑ i ∈ T, g i := by
  let U := S ∪ T ∪ V
  have enlarge (R : Finset I) (sub : R ⊆ U) (v : I → D) (zero : ∀ i ∉ R, v i = 0) :
      ∑ i ∈ R, v i = ∑ i ∈ U, v i :=
    Finset.sum_subset sub (fun i _ hi => zero i hi)
  have hS : S ⊆ U := fun i hi => Finset.mem_union_left _ (Finset.mem_union_left _ hi)
  have hT : T ⊆ U := fun i hi => Finset.mem_union_left _ (Finset.mem_union_right _ hi)
  have hV : V ⊆ U := fun i hi => Finset.mem_union_right _ hi
  apply sub_eq_zero.mp
  rw [enlarge S hS f fzero, enlarge T hT g gzero, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ i ∈ U, h i := Finset.sum_congr rfl fun i _ => diff i
    _ = ∑ i ∈ V, h i := (enlarge V hV h hzero).symm
    _ = 0 := sumZero

variable {k : Type} [Field k] [CharP k 3] [Finite k] (a b : RatFunc k)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
local notation "δ" => geometricCoboundary (shortModel a b)

private abbrev halfLocalForget (p : Place k) :=
  forget (geometricCoboundary ((shortModel a b).map (inclusion p)))

private abbrev halfPairRow (ha : a ≠ 0) (t : selmerGroup a b ha) (p : Place k) :
    localH a b p →ₗ[ZMod 2] ZMod 2 :=
  (finiteTatePairing a b p).flip (localization a b p t.val)

private theorem halfPair_zero_of_kummer (ha : a ≠ 0) (t : selmerGroup a b ha)
    (p : Place k) (c : localH a b p) (hc : halfLocalForget a b p c = 0) :
    halfPairRow a b ha t p c = 0 := by
  have ht : t.val ∈ Selmer.group (localization a b) (localKummer a b) :=
    (selmer_eq a b ha).symm ▸
      (show t.val ∈ AddSubgroup.toZModSubmodule 2 (selmerGroup a b ha) from t.property)
  let : (shortModel a b).IsElliptic := shortModel_elliptic ha
  have hp := (Selmer.mem_group (loc := localization a b) (W := localKummer a b)).mp ht p
  exact ((tateSystem k).self_orthogonal p ((shortModel a b).map (inclusion p)) inferInstance c).mpr
    hc (localization a b p t.val) hp

private theorem halfPair_difference (ha : a ≠ 0) (t : selmerGroup a b ha)
    (y z : HOne δ) (u : globalH a b) (hu : forget δ u = y - z)
    (p : Place k) (c d : localH a b p)
    (hc : halfLocalForget a b p c = allLocalizations a b y p)
    (hd : halfLocalForget a b p d = allLocalizations a b z p) :
    halfPairRow a b ha t p c - halfPairRow a b ha t p d =
      halfPairRow a b ha t p (localization a b p u) := by
  let f := halfLocalForget a b p
  let loc := (Pi.evalAddMonoidHom (fun v => HOne (geometricCoboundary
    ((shortModel a b).map (inclusion v)))) p).comp (allLocalizations a b)
  have hloc : f (localization a b p u) = loc (y - z) :=
    ((fieldLocalisation (shortModel a b) (inclusion p)).forget_commutes u).trans (congrArg loc hu)
  have hdif : f (c - d) = f (localization a b p u) :=
    (map_sub f c d).trans ((congrArg₂ (· - ·) hc hd).trans ((map_sub loc y z).symm.trans hloc.symm))
  have hzero : f (c - d - localization a b p u) = 0 :=
    (map_sub f (c - d) (localization a b p u)).trans (sub_eq_zero.mpr hdif)
  let r := halfPairRow a b ha t p
  have vanish : r (c - d - localization a b p u) = 0 :=
    halfPair_zero_of_kummer a b ha t p _ hzero
  exact (map_sub r c d).symm.trans (sub_eq_zero.mp
    ((map_sub r (c - d) (localization a b p u)).symm.trans vanish))

/-- Normalized mod-two local Tate sums agree for any two ambient halves of
the same class. The finite sets only have to contain the corresponding
localization supports, and the Kummer representatives may be chosen independently. -/
theorem localHalfSum_eq_of_halves (ha : a ≠ 0) (t : selmerGroup a b ha) (y z : HOne δ)
    (halves : (2 : ℕ) • y = (2 : ℕ) • z) (S T : Finset (Place k))
    (support_y : ∀ p ∉ S, allLocalizations a b y p = 0)
    (support_z : ∀ p ∉ T, allLocalizations a b z p = 0)
    (c d : ∀ p : Place k, localH a b p)
    (hc : ∀ p, halfLocalForget a b p (c p) = allLocalizations a b y p)
    (hd : ∀ p, halfLocalForget a b p (d p) = allLocalizations a b z p) :
    (∑ p : S, finiteTatePairing a b p (c p) (localization a b p t.val)) =
      ∑ p : T, finiteTatePairing a b p (d p) (localization a b p t.val) := by
  have twoDiff : (2 : ℕ) • (y - z) = 0 := (nsmul_sub y z 2).trans (sub_eq_zero.mpr halves)
  have liftMem : y - z ∈ (forget δ).range :=
    (forget_range δ (geometric_doubling a b ha)).symm ▸ twoDiff
  have lift : ∃ u : globalH a b, forget δ u = y - z := AddMonoidHom.mem_range.mp liftMem
  obtain ⟨u, hu⟩ := lift
  let r := halfPairRow a b ha t
  let f (p : Place k) := r p (c p)
  let h (p : Place k) := r p (d p)
  let g (p : Place k) := r p (localization a b p u)
  have reciprocal : ∃ V : Finset (Place k), (∀ p ∉ V, g p = 0) ∧ ∑ p ∈ V, g p = 0 :=
    (tateSystem k).reciprocity a b ha u t.val
  obtain ⟨V, Vsupport, Vzero⟩ := reciprocal
  have eq : ∑ p ∈ S, f p = ∑ p ∈ T, h p := sum_eq_of_difference S T V f h g
    (fun p hp => halfPair_zero_of_kummer a b ha t p (c p) ((hc p).trans (support_y p hp)))
    (fun p hp => halfPair_zero_of_kummer a b ha t p (d p) ((hd p).trans (support_z p hp)))
    Vsupport (fun p => halfPair_difference a b ha t y z u hu p (c p) (d p) (hc p) (hd p)) Vzero
  exact (Finset.sum_coe_sort S f).trans (eq.trans (Finset.sum_coe_sort T h).symm)

end
end Fpt.MilneDuality
