import Fpt.References.MilneTate.LocalHilbertFiniteStage

/-! The finite Galois inflation map is defined on mathlib's ordinary H²,
and its images together cover Fpt's continuous cohomological Brauer group. -/
namespace Fpt.MilneTate.BrauerStage
open Fpt.PoonenStoll Fpt.PoonenStoll.Connecting
noncomputable section
variable {K : Type} [Field K]
local notation "Ks" => SeparableClosure K
local notation "Gk" => Gal(Ks/K)

def project (E : Stage K) : finiteCocycles E →+ finiteHTwo E :=
  (groupCohomology.H2π (Rep.ofAlgebraAutOnUnits K E)).hom.toAddMonoidHom

theorem project_surjective (E : Stage K) : Function.Surjective (project E) := by
  intro x
  exact groupCohomology.H2_induction_on x (fun y => ⟨y,rfl⟩)

private def inflatedClass (E : Stage K) : finiteCocycles E →+ Brauer.Group K :=
  (QuotientAddGroup.mk' _).comp (inflate E)

private theorem inflate_boundary (E : Stage K) : (project E).ker ≤ (inflatedClass E).ker := by
  intro z hz
  have zero : groupCohomology.H2π _ z = 0 := hz
  obtain ⟨u,hu⟩ := (groupCohomology.H2π_eq_zero_iff z).mp zero
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  let d : C(Gk,Brauer.Scalars K) := ⟨fun g => embed E (u (res E g)),
    (continuous_of_discreteTopology (f := fun g => embed E (u g))).comp (res E).continuous⟩
  refine ⟨d,Subtype.ext (ContinuousMap.ext (fun ⟨g,h⟩ => ?_))⟩
  have e := congrFun hu (res E g,res E h)
  change (Rep.ofAlgebraAutOnUnits K E).ρ (res E g) (u (res E h)) -
    u (res E g * res E h) + u (res E g) = z.val (res E g,res E h) at e
  change embed E (u (res E g)) + g • embed E (u (res E h)) - embed E (u (res E (g*h))) =
    embed E (z.val (res E g,res E h))
  rw [← e,map_add,map_sub,embed_action,map_mul]
  abel

/-- Inflate the ordinary relative Brauer cohomology of a finite stage. -/
def inflation (E : Stage K) : finiteHTwo E →+ Brauer.Group K :=
  (project E).liftOfSurjective (project_surjective E) ⟨inflatedClass E,inflate_boundary E⟩

theorem inflation_project (E : Stage K) (z : finiteCocycles E) :
    inflation E (project E z) = QuotientAddGroup.mk' _ (inflate E z) :=
  (project E).liftOfRightInverse_comp_apply (Function.surjInv (project_surjective E))
    (Function.rightInverse_surjInv _) ⟨inflatedClass E,inflate_boundary E⟩ z

theorem exists_inflated_class (x : Brauer.Group K) :
    ∃ (E : Stage K) (y : finiteHTwo E), inflation E y = x := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  obtain ⟨E,zE,rfl⟩ := exists_inflated_cocycle z
  exact ⟨E,project E zE,inflation_project E zE⟩

end
end Fpt.MilneTate.BrauerStage
