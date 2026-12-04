import Fpt.Section03.General.TorsionCohomology
import Fpt.Section03.General.TwoTorsionTransport
import Fpt.Section03.General.FiniteRestriction

/-! Triviality on inertia is preserved by the natural transport of geometric
two-torsion cohomology, even when the map on all points intertwines a twist. -/
namespace Fpt.Kummer
noncomputable section
open QuotientAddGroup
variable {G A B : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup A] [AddCommGroup B] [TopologicalSpace A] [TopologicalSpace B]
  [DiscreteTopology A] [DiscreteTopology B] [DistribMulAction G A] [DistribMulAction G B]
  [ContinuousSMul G A] [ContinuousSMul G B]

def TrivialOn (I : Subgroup G) (h : HOneTwo (coboundary G A)) : Prop :=
  (hOneTwoEquivContinuous G A h)∈(restrictHOne (A:=torsionTwo A) I).ker

private theorem trivialOn_mk (I : Subgroup G) (z : torsionTwo (cocycles G A)) :
    TrivialOn I (mk' (boundaryTwo (coboundary G A)).range z) ↔
      ∃ v : torsionTwo A, ∀ h : I, h.val • v.val-v.val=z.val.val h.val := by
  change mk' (coboundary I (torsionTwo A)).range (restrictCocycle I ((torsionCocyclesEquiv G A) z))=0 ↔ _
  rw [mk'_apply,eq_zero_iff]
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v,fun h => congrArg (fun w : cocycles I (torsionTwo A) => (w.val h).val) hv⟩
  · rintro ⟨v,hv⟩
    exact ⟨v,Subtype.ext (funext fun h => Subtype.ext (hv h))⟩

theorem trivialOn_transport (I : Subgroup G) (e : A ≃+ B) (he : EquivariantOnTwo (Γ:=G) e)
    (z : HOneTwo (coboundary G A)) :
    TrivialOn I (transportHOneTwo e he z) ↔ TrivialOn I z := by
  obtain ⟨z,rfl⟩ := mk'_surjective _ z
  rw [transportHOneTwo_mk,trivialOn_mk,trivialOn_mk]
  constructor
  · rintro ⟨v,hv⟩
    let u := (twoTorsionCongr e).symm v
    refine ⟨u,fun h => ?_⟩
    apply e.injective
    rw [map_sub,he h.val u.val u.property]
    change h.val • e (e.symm v.val)-e (e.symm v.val)=e (z.val.val h.val)
    rw [e.apply_symm_apply]
    exact hv h
  · rintro ⟨v,hv⟩
    refine ⟨twoTorsionCongr e v,fun h => ?_⟩
    change h.val • e v.val-e v.val=e (z.val.val h.val)
    rw [←he h.val v.val v.property,←map_sub,hv]

end
end Fpt.Kummer
