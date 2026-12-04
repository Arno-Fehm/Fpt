import Fpt.References.MilneCasselsTate.LocalSupportInertia
import Fpt.References.MilneCasselsTate.LocalSupportGoodReduction
import Fpt.References.MilneCasselsTate.LocalDivision
import Fpt.References.MilneSelmer.GoodPlaces

/-! A two-primary Weil–Châtelet class is locally trivial away from
finitely many places. At a good place where its cocycle's finite stage is
unramified, the localized cocycle vanishes on inertia. -/
namespace Fpt.MilneDuality
open Fpt.CharThree Fpt.CompletedPlace Fpt.EllipticGalois Fpt.Kummer Fpt.MilneSelmer
open Fpt.BrauerReciprocity Fpt.MilneTate.BrauerStage Fpt.PoonenStoll
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

private theorem restrict_inertia_of_stageUnramifiedAt {k : Type} [Field k] [CharP k 3] [Finite k]
    (E : Stage (RatFunc k)) (ν : FinitePlace k) (h : StageUnramifiedAt E (some ν : Place k))
    (g : absoluteInertia ν) : res E (placeRestriction ν g.val) = 1 := by
  let F := RatFunc k
  let p : Place k := some ν
  let K := FieldAt p
  let A : Algebra F K := (inclusion p).toAlgebra
  let B : Algebra F (SeparableClosure K) := ((algebraMap K (SeparableClosure K)).comp (inclusion p)).toAlgebra
  let tower : @IsScalarTower F K (SeparableClosure K) A.toSMul
      (Algebra.toSMul : SMul K (SeparableClosure K)) B.toSMul :=
    IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨j, hj⟩ := fieldRestriction_embedding (inclusion p)
  obtain ⟨n, hn, inside⟩ := h j
  let restrict := stageRestriction j E (unramifiedPlaceStage p n) inside
  have hr : restrict (res (unramifiedPlaceStage p n) g.val) = res E (placeRestriction ν g.val) :=
    stageRestriction_res j E _ inside g.val (placeRestriction ν g.val) (hj g.val)
  exact hr.symm.trans ((congrArg restrict (inertia_restrict_unramifiedPlaceStage ν n hn g)).trans (map_one restrict))

private theorem cocycle_zero_at_finite_stage {K : Type} {A : Type*} [Field K] [AddCommGroup A]
    [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A]
    [DistribMulAction Gal(SeparableClosure K/K) A]
    (z : cocycles Gal(SeparableClosure K/K) A) :
    ∃ E : Stage K, ∀ σ, res E σ = 1 → z.val σ = 0 := by
  let G := Gal(SeparableClosure K/K)
  have : Finite (Set.range z.val) := (isCompact_range z.property.1).finite_of_discrete.to_subtype
  let f (t : G × G) : Set.range z.val := ⟨z.val t.1, t.1, rfl⟩
  obtain ⟨E, v, hv⟩ := GaloisCohomology.exists_finiteGalois_factor_continuous_pair f
    ((z.property.1.comp continuous_fst).subtype_mk _)
  refine ⟨E, fun σ hs => ?_⟩
  have h1 := z.property.2 1 1
  simp only [one_mul, one_smul] at h1
  have zOne : z.val 1 = 0 := add_left_cancel (h1.symm.trans (add_zero (z.val 1)).symm)
  have hσ : f (σ, 1) = f (1, 1) := by
    change AlgEquiv.restrictNormalHom E.toIntermediateField σ = 1 at hs
    rw [← hv σ 1, ← hv 1 1, hs, map_one]
  exact (congrArg Subtype.val hσ).trans zOne

variable {k : Type} [Field k] [CharP k 3] [Finite k] (a b : RatFunc k)
local notation "F" => RatFunc k
local notation "W" => shortModel a b
local notation "G" => Gal(SeparableClosure F/F)
local notation "Z" => cocycles G (Points W (SeparableClosure F))
local notation "δ" => geometricCoboundary W
local notation "cl" => QuotientAddGroup.mk' (AddMonoidHom.range δ)

private theorem localization_zero_of_inertia_zero (ha : a ≠ 0) (n : ℕ) (z : Z)
    (killed : (2 ^ n : ℕ) • cl z = 0)
    (ν : FinitePlace k) (good : ν ∉ badPlaces a b)
    (hz : ∀ g : absoluteInertia ν, z.val (placeRestriction ν g.val) = 0) :
    allLocalizations a b (cl z) (some ν) = 0 := by
  let p : Place k := some ν
  let j := inclusion p
  let E := shortModel a b
  let : E.IsElliptic := shortModel_elliptic ha
  let : (E.map j).HasGoodReduction (integers (FieldAt p)) := good_off_badPlaces ha good
  let loc := fieldLocalisation E j
  have localKilled : (2 ^ n : ℕ) • loc.hOne (cl z) = 0 :=
    (map_nsmul loc.hOne _ _).symm.trans ((congrArg loc.hOne killed).trans (map_zero _))
  apply local_class_zero_of_pow_two ν (E.map j) n (loc.cocycles z) _ localKilled
  intro g
  change loc.points (z.val (placeRestriction ν g.val)) = 0
  exact (congrArg loc.points (hz g)).trans (map_zero _)

/-- A global Weil–Châtelet class annihilated by a power of two has only
finitely many nontrivial localizations. -/
theorem finite_localSupport_of_pow_two (ha : a ≠ 0) (n : ℕ) (y : HOne δ)
    (killed : (2 ^ n : ℕ) • y = 0) : {p : Place k | allLocalizations a b y p ≠ 0}.Finite := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective (AddMonoidHom.range δ) y
  obtain ⟨E, factored⟩ := cocycle_zero_at_finite_stage z
  refine (((Set.finite_singleton (none : Place k)).union
    ((finite_badPlaces a b).image Option.some)).union (finite_stage_ramification E)).subset ?_
  intro p hp
  by_contra excluded
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or, not_not] at excluded
  cases p with
  | none => exact excluded.1.1 rfl
  | some ν =>
    have good : ν ∉ badPlaces a b := fun bad => excluded.1.2 ⟨ν, bad, rfl⟩
    exact hp (localization_zero_of_inertia_zero a b ha n z killed ν good (fun g =>
      factored (placeRestriction ν g.val) (restrict_inertia_of_stageUnramifiedAt E ν excluded.2 g)))

/-- A global Weil–Châtelet class annihilated by two has only finitely many
nontrivial localizations. -/
theorem finite_localSupport_of_two_nsmul_eq_zero (ha : a ≠ 0) (y : HOne δ)
    (hy : (2 : ℕ) • y = 0) : {p : Place k | allLocalizations a b y p ≠ 0}.Finite :=
  finite_localSupport_of_pow_two a b ha 1 y (by simpa only [pow_one] using hy)

end
end Fpt.MilneDuality
