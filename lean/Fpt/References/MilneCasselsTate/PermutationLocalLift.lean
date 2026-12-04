import Fpt.References.MilneSelmer.StabilizerCharacters

/-! Lift an elliptic cocycle to the permutation module while preserving
an explicit coboundary on a subgroup. -/
namespace Fpt.MilneCasselsTate
open Fpt.Kummer Fpt.MilneLocalEuler Fpt.MilneLocalEuler.Shapiro Fpt.MilneSelmer MulAction
noncomputable section
variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [DiscreteTopology V]
  [DistribMulAction G V] [ContinuousSMul G V]
  [Module (ZMod 2) V] [Fintype (NonzeroPoints V)]

theorem exists_permutation_local_lift (three : Nat.card (NonzeroPoints V) = 3)
    {I : Type*} (ρ : I → G) (z : cocycles G V) (v : V)
    (hv : ∀ i, z.val (ρ i) = ρ i • v - v) :
    ∃ c : cocycles G (Functions (NonzeroPoints V)),
      (∀ r, stabilizerCharacters three (QuotientAddGroup.mk' _ z) r = evaluateCocycles r c) ∧
      ∃ f : Functions (NonzeroPoints V), ∀ i, c.val (ρ i) = ρ i • f - f := by
  let e := permutationSplitting V three
  let s := splitCocyclesEquiv e (permutationSplitting_smul V three (G := G))
  let p := (AddMonoidHom.id (Character G)).prodMap (QuotientAddGroup.mk' (coboundary G V).range)
  let c := s.symm (0,z)
  have pair : (permutationHOneEquiv G V three).symm (0, QuotientAddGroup.mk' _ z) = QuotientAddGroup.mk' _ c := by
    apply (permutationHOneEquiv G V three).symm_apply_eq.mpr
    exact (congrArg p (s.apply_symm_apply (0,z))).symm
  refine ⟨c, fun r => ?_, e.symm (0,v), fun i => ?_⟩
  · unfold stabilizerCharacters
    rw [pair, evaluate_mk]
  · apply e.injective
    change e (e.symm (0,z.val (ρ i))) = _
    rw [e.apply_symm_apply, map_sub, permutationSplitting_smul, e.apply_symm_apply, hv]
    simp

end
end Fpt.MilneCasselsTate
