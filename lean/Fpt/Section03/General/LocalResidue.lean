import Fpt.Section03.General.HenselAt
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! The residue field of the completed finite place is canonically the
polynomial residue field. Integral elements of the completion can be
approximated by polynomials modulo the maximal ideal. -/

namespace Fpt.CompletedPlace
noncomputable section
open Polynomial Filter Topology
variable {k : Type} [Field k]

private theorem approximate_rational (P : Place k) (x : FieldAt P) :
    ∃ y : RatFunc k, Valued.v (inclusion P y-x)<1 := by
  let v : Valuation (FieldAt P) Γ := Valued.v
  let U := {y : FieldAt P | v (y-x)<1}
  have hU : U ∈ 𝓝 x := by
    refine Valued.mem_nhds.mpr ⟨1,fun t ht => ?_⟩
    change v.restrict (t-x)<1 at ht
    change v (t-x)<1
    rw [← v.map_one]
    exact v.restrict_lt_iff.mp (by simpa using ht)
  obtain ⟨z,hz⟩ := UniformSpace.Completion.denseRange_coe.mem_nhds hU
  exact ⟨WithVal.equiv P.val z,hz⟩

private theorem approximate_polynomial (ν : FinitePlace k) (x : RatFunc k)
    (hx : Valued.v (inclusion (some ν) x) ≤ 1) :
    ∃ f : k[X], Valued.v (inclusion (some ν) x-polynomialMap (some ν) f)<1 := by
  let P : Place k := some ν
  let ρ := Ideal.Quotient.mk ν.asIdeal
  let J := polynomialMap P
  let X₀ := inclusion P x
  let v : Valuation (FieldAt P) Γ := Valued.v
  let : Field (k[X] ⧸ ν.asIdeal) := Ideal.Quotient.field ν.asIdeal
  have hx' : v X₀≤1 := hx
  have hfrac : X₀*J x.denom=J x.num := by
    have he : x*algebraMap k[X] (RatFunc k) x.denom=algebraMap k[X] (RatFunc k) x.num :=
      (eq_div_iff (RatFunc.algebraMap_ne_zero x.denom_ne_zero)).mp x.num_div_denom.symm
    exact (map_mul (inclusion P) ..).symm.trans (congrArg (inclusion P) he)
  have hd : ρ x.denom≠0 := by
    intro he
    have hn : ρ x.num≠0 := by
      intro e
      obtain ⟨y,z,h⟩ := x.isCoprime_num_denom
      have t := congrArg ρ h
      simp [e,he] at t
    have hden : v (J x.denom)<1 := (value_poly_small ν _).mpr he
    have hnum : v (J x.num)=1 := (value_poly_unit ν _).mpr hn
    have hle : v (J x.num)≤v (J x.denom) := by
      rw [← hfrac,map_mul]
      simpa using mul_le_mul_of_nonneg_right hx' (zero_le : 0≤v (J x.denom))
    exact hden.not_ge (hnum ▸ hle)
  obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective (I:=ν.asIdeal) (ρ x.num/ρ x.denom)
  change ρ r=ρ x.num/ρ x.denom at hr
  have hm : ρ (x.num-r*x.denom)=0 := by rw [map_sub,map_mul,(eq_div_iff hd).mp hr,sub_self]
  have hprod : (X₀-J r)*J x.denom=J (x.num-r*x.denom) := by
    rw [sub_mul,hfrac,map_sub,map_mul]
  refine ⟨r,?_⟩
  have hnear := (value_poly_small ν _).mpr hm
  change v (J (x.num-r*x.denom))<1 at hnear
  rwa [← hprod,map_mul,(value_poly_unit ν _).mpr hd,mul_one] at hnear

theorem approximate_integer (ν : FinitePlace k) (x : integers (FieldAt (some ν : Place k))) :
    ∃ f : k[X], Valued.v ((x : FieldAt (some ν : Place k))-polynomialMap (some ν) f)<1 := by
  let P : Place k := some ν
  let v : Valuation (FieldAt P) Γ := Valued.v
  obtain ⟨r,hr⟩ := approximate_rational P x
  have hr' : v (inclusion P r-(x:FieldAt P))<1 := hr
  have hv : v (inclusion P r)≤1 := by
    rw [← sub_add_cancel (inclusion P r) (x:FieldAt P)]
    exact (v.map_add ..).trans (max_le hr'.le x.property)
  obtain ⟨f,hf⟩ := approximate_polynomial ν r hv
  refine ⟨f,?_⟩
  have h' : v ((x:FieldAt P)-inclusion P r)<1 := by
    rw [← neg_sub (inclusion P r),v.map_neg]
    exact hr'
  change v ((x : FieldAt P)-polynomialMap P f)<1
  rw [← sub_add_sub_cancel (x : FieldAt P) (inclusion P r) (polynomialMap P f)]
  exact (v.map_add ..).trans_lt (max_lt h' hf)

theorem residue_zero_iff {K : Type*} [Field K] [Valued K Γ] (x : integers K) :
    IsLocalRing.residue (integers K) x=0 ↔ Valued.v (x:K)<1 := by
  rw [IsLocalRing.residue_eq_zero_iff,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
  exact Valuation.Integer.not_isUnit_iff_valuation_lt_one

/-- The field of residues of the actual completion at a finite place. -/
def residueEquiv (ν : FinitePlace k) :
    (k[X] ⧸ ν.asIdeal) ≃+* IsLocalRing.ResidueField (integers (FieldAt (some ν : Place k))) := by
  let O := integers (FieldAt (some ν : Place k))
  let ψ := (IsLocalRing.residue O).comp (integralMap ν)
  have hker (f : k[X]) : ψ f=0 ↔ f∈ν.asIdeal :=
    (residue_zero_iff (integralMap ν f)).trans ((value_poly_small ν f).trans Ideal.Quotient.eq_zero_iff_mem)
  let q := Ideal.Quotient.lift ν.asIdeal ψ (fun x hx => (hker x).mpr hx)
  let : Field (k[X] ⧸ ν.asIdeal) := Ideal.Quotient.field ν.asIdeal
  refine RingEquiv.ofBijective q ⟨q.injective,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective (I:=IsLocalRing.maximalIdeal O) y
  obtain ⟨r,hr⟩ := approximate_integer ν x
  refine ⟨Ideal.Quotient.mk ν.asIdeal r,?_⟩
  change IsLocalRing.residue O (integralMap ν r)=IsLocalRing.residue O x
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [←map_sub,residue_zero_iff]
  exact hr

theorem finite_completed_residue [Finite k] (ν : FinitePlace k) :
    Finite (IsLocalRing.ResidueField (integers (FieldAt (some ν : Place k)))) := by
  let := finite_residue ν
  exact Finite.of_equiv _ (residueEquiv ν).toEquiv

end
end Fpt.CompletedPlace
