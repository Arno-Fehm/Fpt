import Fpt.References.MilneTate.KummerIndexIntegral
import Fpt.References.MilneTate.KummerIndexScaling
import Fpt.References.MilneLocalEuler.LocalFields

/-! The local Kummer index for every elliptic equation over a completion
of a rational function field in characteristic three. -/
namespace Fpt.MilneTate
noncomputable section
open Fpt.Kummer Fpt.EllipticGalois Fpt.CompletedPlace ValuativeRel IsLocalRing
attribute [local instance] Classical.decEq
open scoped NNReal
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 130000

private theorem henselian_of_eq {K : Type} [Field K] (R S : Subring K) [IsLocalRing R]
    [IsLocalRing S] (eq : R = S) [HenselianRing R (maximalIdeal R)] :
    HenselianRing S (maximalIdeal S) := by subst S; infer_instance

theorem finiteTwoIndex_localField (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [ProperSpace K] [CharP K 3] (E : WeierstrassCurve K) [E.IsElliptic] :
    HasFiniteTwoIndex E.toAffine.Point := by
  letI := NormedField.toValued (K:=K)
  let w : Valuation K ℝ≥0 := Valued.v
  letI : ValuativeRel K := .ofValuation w
  letI : w.Compatible := .ofValuation w
  letI : IsValuativeTopology K := IsValuativeTopology.of_zero (by
    intro s
    rw [Valued.mem_nhds_zero (Γ₀ := ℝ≥0)]
    simpa only [sub_zero] using w.exists_setOfPred_restrict_le_iff (0:K) s)
  letI : w.RankOne := inferInstanceAs (NormedField.valuation (K:=K)).RankOne
  letI : IsNonarchimedeanLocalField K :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := (isNontrivial_iff_isNontrivial w).mpr inferInstance }
  have hr : 𝒪[K] = w.integer := by
    ext t
    exact (isEquiv (valuation K) w).le_one_iff_le_one
  letI : IsDiscreteValuationRing w.integer := by rw [← hr]; infer_instance
  letI : HenselianRing w.integer (maximalIdeal w.integer) := henselian_of_eq _ _ hr
  obtain ⟨d,hd,hi⟩ := exists_integral_scaling w E
  letI : (scaledModel E d).IsElliptic := scaledModel_isElliptic E hd
  exact (integral_finiteTwoIndex (scaledModel E d)).congr (scalingEquiv E hd).symm

/-- Rational points over every finite or infinite completion have a
finite-index subgroup with bijective doubling. -/
theorem elliptic_finiteTwoIndex {k : Type} [Field k] [CharP k 3] [Finite k]
    (P : Place k) (E : WeierstrassCurve (FieldAt P)) [E.IsElliptic] :
    HasFiniteTwoIndex (Points E (FieldAt P)) := by
  let K := FieldAt P
  let v : Valuation K Γ := Valued.v
  let : CharP K 3 := charP_of_injective_ringHom (inclusion P).injective 3
  letI : v.IsNontrivial := valuation_nontrivial P
  letI : v.RankOne := Valuation.IsRankOneDiscrete.rankOne v (by norm_num : (1:ℝ≥0)<2)
  letI := Valued.toNontriviallyNormedField K Γ
  letI : IsDiscreteValuationRing v.integer := integers_dvr P
  letI : Finite (ResidueField v.integer) := by
    cases P with
    | none => exact Fpt.MilneLocalEuler.finite_infinity_residue
    | some ν => exact finite_completed_residue ν
  letI : ProperSpace K := (Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField
    (K:=K) (Γ₀:=Γ)).mpr ⟨inferInstance,inferInstance,inferInstance⟩
  exact finiteTwoIndex_localField K E

/-- The Kummer image of any elliptic curve over a local completion has
the cardinality of its rational two-torsion, independently of reduction. -/
theorem elliptic_localKummer_card {k : Type} [Field k] [CharP k 3] [Finite k]
    (P : Place k) (E : WeierstrassCurve (FieldAt P)) [E.IsElliptic] :
    Nat.card (forget (geometricCoboundary E)).ker = Nat.card (torsionTwo (Points E (FieldAt P))) := by
  let : CharP (FieldAt P) 3 := charP_of_injective_ringHom (inclusion P).injective 3
  exact (Nat.card_congr (Fpt.MilneGoodReduction.rationalModTwoEquivKummer E).toEquiv).symm.trans
    (elliptic_finiteTwoIndex P E).card

end
end Fpt.MilneTate
