import Fpt.References.MilneCasselsTate.PermutationHTwo
import Fpt.References.MilneTate.CupRestriction

/-! Pullback of a scalar class read off at a stabilizer. -/
namespace Fpt.MilneCasselsTate
open Fpt.MilneLocalEuler Fpt.MilneTate Fpt.PoonenStoll.Connecting MulAction
noncomputable section

/-- Changing the topological Galois group along an isomorphism preserves H² of signs. -/
def signHTwoCongr {G H : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [Group H] [TopologicalSpace H] [ContinuousMul H] (e : G ≃ₜ* H) :
    hTwo G MuTwo ≃+ hTwo H MuTwo where
  toFun := restrictMuTwo ⟨e.symm.toMulEquiv.toMonoidHom, e.symm.continuous⟩
  invFun := restrictMuTwo ⟨e.toMulEquiv.toMonoidHom, e.continuous⟩
  left_inv z := by
    obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective (differential : C(G,MuTwo) →+ _).range z
    apply congrArg (QuotientAddGroup.mk' _)
    apply Subtype.ext
    exact ContinuousMap.ext fun ⟨g,h⟩ => congrArg (fun z => u.val z)
      (Prod.ext (e.symm_apply_apply g) (e.symm_apply_apply h))
  right_inv z := by
    obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective (differential : C(H,MuTwo) →+ _).range z
    apply congrArg (QuotientAddGroup.mk' _)
    apply Subtype.ext
    exact ContinuousMap.ext fun ⟨g,h⟩ => congrArg (fun z => u.val z)
      (Prod.ext (e.apply_symm_apply g) (e.apply_symm_apply h))
  map_add' _ _ := map_add _ _ _

theorem restrict_signHTwoCongr {G H J : Type*}
    [Group G] [TopologicalSpace G] [ContinuousMul G]
    [Group H] [TopologicalSpace H] [ContinuousMul H]
    [Group J] [TopologicalSpace J] [ContinuousMul J]
    (e : G ≃ₜ* H) (d : J →ₜ* H) (w : hTwo G MuTwo) :
    restrictMuTwo d (signHTwoCongr e w) = restrictMuTwo ((e.symm : H →ₜ* G).comp d) w := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (differential : C(G,MuTwo) →+ _).range w
  rfl

theorem restrict_stabilizerHTwo_permutation {G J V : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group J] [TopologicalSpace J] [ContinuousMul J]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [DiscreteTopology V]
    [DistribMulAction G V] [ContinuousSMul G V] [Module (ZMod 2) V] [Fintype (NonzeroPoints V)]
    (three : Nat.card (NonzeroPoints V) = 3) (r : NonzeroPoints V)
    (d : J →ₜ* stabilizer G r) (w : hTwo G V) :
    restrictMuTwo d (stabilizerHTwo r (ellipticPermutationHTwo three w)) =
      mapHTwo ((⟨(stabilizer G r).subtype,continuous_subtype_val⟩ : stabilizer G r →ₜ* G).comp d)
        (torsionSignAt three r) continuous_of_discreteTopology
        (fun h => torsionSignAt_invariant three r (d h)) w := by
  rw [stabilizerHTwo_permutation]
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (differential : C(G,V) →+ _).range w
  rfl

section Permutation
variable {G H J V A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [ContinuousMul H]
    [Group J] [TopologicalSpace J] [ContinuousMul J]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [DiscreteTopology V]
    [DistribMulAction G V] [ContinuousSMul G V] [Module (ZMod 2) V] [Fintype (NonzeroPoints V)]
    [AddCommGroup A]
    (three : Nat.card (NonzeroPoints V) = 3) (r : NonzeroPoints V)
    (e : stabilizer G r ≃ₜ* H) (d : J →ₜ* H)

def permutationSignVia (t : A →+ hTwo G V) : A →+ hTwo H MuTwo :=
  (signHTwoCongr e).toAddMonoidHom.comp
    ((stabilizerHTwo (G := G) r).comp ((ellipticPermutationHTwo (G := G) three).comp t))

def localPermutationSign : hTwo G V →+ hTwo J MuTwo :=
  let q := (e.symm : H →ₜ* stabilizer G r).comp d
  mapHTwo ((⟨(stabilizer G r).subtype,continuous_subtype_val⟩ : stabilizer G r →ₜ* G).comp q)
    (torsionSignAt three r) continuous_of_discreteTopology (fun h => torsionSignAt_invariant three r (q h))

theorem restrict_permutationSignVia (t : A →+ hTwo G V) (x : A) :
    restrictMuTwo d (permutationSignVia three r e t x) = localPermutationSign three r e d (t x) :=
  (restrict_signHTwoCongr e d _).trans
    (restrict_stabilizerHTwo_permutation three r ((e.symm : H →ₜ* stabilizer G r).comp d) (t x))
end Permutation

end
end Fpt.MilneCasselsTate
