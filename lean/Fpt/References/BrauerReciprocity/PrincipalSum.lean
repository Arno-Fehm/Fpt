import Fpt.References.BrauerReciprocity.InvariantSum
import Fpt.References.MilneTate.FunctionFieldPlaces
import Nyll.AlgebraicCurves.Places.Rational.RatFuncHasPrincipalDivisors

/-! A local invariant formula given by the order of a rational function
times the residue degree implies global reciprocity, including infinity. -/
namespace Fpt.BrauerReciprocity
open Fpt.PoonenStoll Fpt.PoonenStoll.HomogeneousSpace Fpt.MilneTate
open AlgebraicCurve Fpt.CompletedPlace
noncomputable section
variable {k : Type} [Field k]

theorem sum_orders (a : (RatFunc k)ˣ) :
    ∃ t : Finset (Fpt.Place k),
      (∀ v ∉ t, (curvePlace k v).ord (a : RatFunc k) = 0) ∧
      ∑ v ∈ t, (curvePlace k v).ord (a : RatFunc k) * ((curvePlace k v).deg : ℤ) = 0 := by
  classical
  let e := curvePlaceEquiv k
  obtain ⟨D,hD,hdeg⟩ := (RationalFunctionField.hasPrincipalDivisors k).exists_divisor _ a.ne_zero
  refine ⟨D.support.map e.symm.toEmbedding,?_,?_⟩
  · intro v hv
    rw [← hD]
    apply Finsupp.notMem_support_iff.mp
    intro h
    exact hv (Finset.mem_map.mpr ⟨e v,h,e.symm_apply_apply v⟩)
  · change ∑ v ∈ D.support.map e.symm.toEmbedding, (e v).ord _ * ((e v).deg : ℤ) = 0
    rw [Finset.sum_map]
    simpa only [Equiv.coe_toEmbedding,Equiv.apply_symm_apply,← hD] using
      (show ∑ w ∈ D.support, D w * (w.deg : ℤ) = 0 from hdeg)

set_option maxHeartbeats 1500000 in
/-- It suffices to compute the restrictions of each class using one
rational function and one element of ℚ/ℤ common to all its places. -/
theorem reciprocity_of_order_formula (inv : ∀ v : Fpt.Place k, Brauer.Group (FieldAt v) →+ QModZ)
    (inj : ∀ v, Function.Injective (inv v))
    (formula : ∀ c : Brauer.Group (RatFunc k), ∃ (a : (RatFunc k)ˣ) (q : QModZ),
      ∀ v, inv v (Brauer.restriction (inclusion v) c) =
        ((curvePlace k v).ord (a : RatFunc k) * ((curvePlace k v).deg : ℤ)) • q) :
    ∃ r : ReciprocityData k, r.invariant = inv := by
  have hs (x : Brauer.Group (RatFunc k)) : ∃ t : Finset (Fpt.Place k),
      (∀ v ∉ t, inv v (Brauer.restriction (inclusion v) x) = 0) ∧
      ∑ v ∈ t, inv v (Brauer.restriction (inclusion v) x) = 0 := by
    obtain ⟨a,q,hq⟩ := formula x
    obtain ⟨t,hoff,hsum⟩ := sum_orders (k:=k) a
    refine ⟨t,fun v hv => by rw [hq,hoff v hv,zero_mul,zero_smul],?_⟩
    simp only [hq,← Finset.sum_smul,hsum,zero_smul]
  exact exists_invariantData_of_finite_sum (C := Brauer.Group (RatFunc k))
    (Cv := fun v : Fpt.Place k => Brauer.Group (FieldAt v))
    (fun v => Brauer.restriction (inclusion v)) inv inj hs

end
end Fpt.BrauerReciprocity
