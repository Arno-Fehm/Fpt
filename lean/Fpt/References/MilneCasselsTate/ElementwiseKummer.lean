import Fpt.References.MilneSelmer.StabilizerCharacters
import Fpt.Section03.General.FrobeniusCohomology
import Fpt.Section03.General.PlaceRestriction

/-! Two locally trivial elliptic two-torsion cocycles represent the same
global class. The group-theoretic argument uses the Shapiro characters
on the three nonzero points. Chebotarev tests individual Galois elements. -/
namespace Fpt.MilneCasselsTate
open Fpt.Kummer Fpt.MilneLocalEuler Fpt.MilneSelmer Fpt.CompletedPlace
noncomputable section

section Characters
variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [DiscreteTopology V]
  [DistribMulAction G V] [ContinuousSMul G V] [Module (ZMod 2) V]
  [Fintype (NonzeroPoints V)] (three : Nat.card (NonzeroPoints V) = 3)
include three

/-- In the elliptic two-torsion module, if a cocycle is a coboundary on
each element, its global H¹ class is zero. The witnessing point may initially
depend on the element. -/
theorem class_zero_of_elementwise_principal (z : cocycles G V)
    (principal : ∀ g : G, ∃ v : V, z.val g = g • v - v) :
    QuotientAddGroup.mk' (coboundary G V).range z = 0 := by
  apply stabilizerCharacters_injective three
  funext x
  apply ContinuousMonoidHom.ext
  intro h
  obtain ⟨v,hv⟩ := principal h.val
  let d := z - coboundary G V v
  have hd : d.val h.val = 0 := sub_eq_zero.mpr hv
  have same : QuotientAddGroup.mk' (coboundary G V).range d = QuotientAddGroup.mk' _ z := by
    change QuotientAddGroup.mk' _ (z - coboundary G V v) = _
    rw [map_sub, show QuotientAddGroup.mk' (coboundary G V).range (coboundary G V v) = 0 from
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨v,rfl⟩,sub_zero]
  have e := stabilizerCharacters_eq_one three d x h hd
  rw [same] at e
  have e0 := stabilizerCharacters_eq_one three (0 : cocycles G V) x h rfl
  rw [map_zero] at e0
  exact e.trans e0.symm
end Characters

section Chebotarev
variable {k X : Type} [Field k] [Finite k]

abbrev GlobalGalois (k : Type) [Field k] := Gal(SeparableClosure (RatFunc k)/RatFunc k)

/-- The portion of Chebotarev used to detect a locally trivial torsor. -/
def PermutationDetection (k : Type) [Field k] : Prop :=
  ∀ (X : Type) (r : GlobalGalois k →* Equiv.Perm X), IsOpen (r.ker : Set (GlobalGalois k)) →
    ∀ g : GlobalGalois k, ∃ (ν : FinitePlace k) (s : GlobalGalois k), ∃ t,
      r (placeRestriction ν t) = r (s*g*s⁻¹)

/-- Every global permutation in the given open-kernel representation is
conjugate to the image of an element of an actual finite-place decomposition
group, so a fixed point there gives a fixed point for the prescribed element. -/
theorem exists_fixed_of_locally_fixed (detect : PermutationDetection k)
    (r : GlobalGalois k →* Equiv.Perm X) (openKer : IsOpen (r.ker : Set (GlobalGalois k)))
    (loc : ∀ ν : FinitePlace k, ∃ x : X, ∀ h, r (placeRestriction ν h) x = x) (g : GlobalGalois k) :
    ∃ x : X, r g x = x := by
  obtain ⟨ν,h,t,hit⟩ := detect X r openKer g
  obtain ⟨x,hx⟩ := loc ν
  have e : r (h*g*h⁻¹) x = x := (congrArg (fun p : Equiv.Perm X => p x) hit).symm.trans (hx t)
  refine ⟨(r h).symm x, (r h).injective ?_⟩
  simpa only [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
    Equiv.apply_symm_apply] using e

theorem elementwise_principal_of_local (detect : PermutationDetection k) {V : Type} [AddCommGroup V] [Finite V]
    [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    [DistribMulAction (GlobalGalois k) V] [ContinuousSMul (GlobalGalois k) V]
    (z : cocycles (GlobalGalois k) V)
    (loc : ∀ ν : FinitePlace k, ∃ v : V, ∀ h,
      z.val (placeRestriction ν h) = placeRestriction ν h • v - v) :
    ∀ g : GlobalGalois k, ∃ v : V, z.val g = g • v - v := by
  let r := affineAction z.val z.property.2
  have fixed (ν : FinitePlace k) : ∃ v : V, ∀ h, r (placeRestriction ν h) v = v := by
    obtain ⟨v,hv⟩ := loc ν
    refine ⟨-v,fun h => ?_⟩
    change z.val (placeRestriction ν h) + placeRestriction ν h • (-v) = -v
    rw [hv,smul_neg]
    abel
  intro g
  obtain ⟨w,hw⟩ := exists_fixed_of_locally_fixed detect r (Fpt.ResidueGalois.open_cocycle_affine_kernel z) fixed g
  change z.val g + g • w = w at hw
  refine ⟨-w,?_⟩
  rw [smul_neg]
  exact (eq_sub_of_add_eq hw).trans (by abel)
end Chebotarev

end
end Fpt.MilneCasselsTate
