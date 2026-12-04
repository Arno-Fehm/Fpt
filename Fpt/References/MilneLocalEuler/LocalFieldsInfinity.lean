import Fpt.Section03.General.LocalExtensions

/-! The residue field at infinity is represented by constants: cancel the
leading term of an integral rational function and use density in the completion. -/

namespace Fpt.MilneLocalEuler
noncomputable section
open Fpt.CompletedPlace Polynomial Filter Topology
attribute [local instance] Classical.decEq

variable {k : Type} [Field k]
private abbrev infinityPlace (k : Type) [Field k] : Place k := none

private theorem infinity_approx (x : RatFunc k) (hx : RatFunc.inftyValuation k x ≤ 1) :
    ∃ c : k, RatFunc.inftyValuation k (x - RatFunc.C c) < 1 := by
  by_cases h : RatFunc.inftyValuation k x < 1
  · exact ⟨0,by simpa using h⟩
  have hv : RatFunc.inftyValuation k x = 1 := le_antisymm hx (le_of_not_gt h)
  have hx0 : x ≠ 0 := by intro he; simp [he] at hv
  have he : x.intDegree = 0 := by
    rw [RatFunc.inftyValuation_apply,RatFunc.inftyValuation_of_nonzero k hx0,
      ← WithZero.exp_zero,WithZero.exp_inj] at hv
    exact hv
  let c := x.num.leadingCoeff
  have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero hx0)
  have hd : x.num.natDegree = x.denom.natDegree := by
    unfold RatFunc.intDegree at he; omega
  let p := x.num - C c * x.denom
  have hdeg : p.degree < x.denom.degree := by
    have eq_deg : x.num.degree = x.denom.degree := by
      rw [degree_eq_natDegree (RatFunc.num_ne_zero hx0),degree_eq_natDegree x.denom_ne_zero,hd]
    rw [← eq_deg]
    exact degree_sub_lt_left (eq_deg.trans (degree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hc) _).symm)
      (RatFunc.num_ne_zero hx0) (x.monic_denom.leadingCoeff_C_mul c).symm
  have hfrac : x - RatFunc.C c =
      algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) x.denom := by
    dsimp [p]
    rw [map_sub,map_mul,RatFunc.algebraMap_C,sub_div,x.num_div_denom]
    simp [RatFunc.algebraMap_ne_zero x.denom_ne_zero]
  refine ⟨c,?_⟩
  rw [hfrac]
  by_cases hp : p = 0
  · simp [hp]
  have hpdeg : p.natDegree < x.denom.natDegree := (natDegree_lt_iff_degree_lt hp).mpr
    ((degree_eq_natDegree x.denom_ne_zero) ▸ hdeg)
  have hpos : 0 < RatFunc.inftyValuation k (algebraMap k[X] (RatFunc k) x.denom) :=
    zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr (RatFunc.algebraMap_ne_zero x.denom_ne_zero))
  rw [Valuation.map_div,div_lt_one₀ hpos,
    RatFunc.inftyValuation_apply,RatFunc.inftyValuation.polynomial _ hp,RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation.polynomial _ x.denom_ne_zero,WithZero.exp_lt_exp]
  exact_mod_cast hpdeg

/-- The constant field inside the valuation ring at infinity. -/
def infinityConstantInteger (k : Type) [Field k] :
    k →+* integers (FieldAt (infinityPlace k)) := by
  let P := infinityPlace k
  let K := FieldAt P
  let O := integers K
  let v : Valuation K Γ := Valued.v
  have value_const (c : k) : v (inclusion P (RatFunc.C c)) ≤ 1 := by
    rw [show v (inclusion P (RatFunc.C c)) = P.val (RatFunc.C c) from value_inclusion P _]
    change RatFunc.inftyValuation k (RatFunc.C c) ≤ 1
    by_cases hc : c=0
    · simp [hc]
    · exact (RatFunc.inftyValuation.C k hc).le
  exact ((inclusion P).comp RatFunc.C).codRestrict O value_const

/-- Every residue class in the completion at infinity contains a constant. -/
theorem infinityConstantResidue_surjective :
    Function.Surjective ((IsLocalRing.residue _).comp (infinityConstantInteger k)) := by
  let P := infinityPlace k
  let K := FieldAt P
  let O := integers K
  let v : Valuation K Γ := Valued.v
  intro y
  obtain ⟨a,rfl⟩ := IsLocalRing.residue_surjective y
  have hn : {b : K | v (b-a) < 1} ∈ 𝓝 (a : K) := by
    apply Valued.mem_nhds.mpr
    refine ⟨1,fun b hb => ?_⟩
    change v.restrict (b-a) < 1 at hb
    change v (b-a) < 1
    rw [← v.map_one]
    exact v.restrict_lt_iff.mp (by simpa using hb)
  obtain ⟨b,hb⟩ := UniformSpace.Completion.denseRange_coe.mem_nhds hn
  let r := WithVal.equiv P.val b
  have hr : v (inclusion P r - (a : K)) < 1 := hb
  have hr' : v (inclusion P r) ≤ 1 := by
    rw [← sub_add_cancel (inclusion P r) (a : K)]
    exact (v.map_add ..).trans (max_le hr.le a.property)
  obtain ⟨c,hc⟩ := infinity_approx r ((value_inclusion P r) ▸ hr')
  have hc' : v (inclusion P r - inclusion P (RatFunc.C c)) < 1 := by
    rw [← map_sub]; exact (value_inclusion P _) ▸ hc
  refine ⟨c,Eq.symm (sub_eq_zero.mp ?_)⟩
  change IsLocalRing.residue O a - IsLocalRing.residue O (infinityConstantInteger k c) = 0
  rw [← map_sub,residue_zero_iff]
  change v ((a : K) - inclusion P (RatFunc.C c)) < 1
  rw [← sub_add_sub_cancel (a : K) (inclusion P r) (inclusion P (RatFunc.C c))]
  apply (v.map_add ..).trans_lt
  rw [← neg_sub (inclusion P r) (a : K),v.map_neg]
  exact max_lt hr hc'

theorem finite_infinity_residue [Finite k] :
    Finite (IsLocalRing.ResidueField (integers (FieldAt (infinityPlace k)))) :=
  Finite.of_surjective _ infinityConstantResidue_surjective

end
end Fpt.MilneLocalEuler
