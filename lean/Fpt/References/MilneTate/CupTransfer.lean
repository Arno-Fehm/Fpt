import Fpt.References.MilneLocalEuler.ShapiroOrbit
import Fpt.References.MilneTate.CupTwo

/-! Corestriction in degree two for the stabilizer of a point in a
finite transitive G-set, with trivial sign coefficients. The same
transporters give the inverse to evaluation in degree-one Shapiro. -/
namespace Fpt.MilneTate
open Fpt.PoonenStoll.Connecting Fpt.MilneLocalEuler.Shapiro MulAction
noncomputable section
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MulAction G X] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X]
  [IsPretransitive G X] [Fintype X] (r : X)
local notation "H" => stabilizer G r

private def traceOne (u : C(H,MuTwo)) : C(G,MuTwo) where
  toFun g := ∑ x, u (transfer r g x)
  continuous_toFun := continuous_finsetSum _ fun x _ =>
    u.continuous.comp ((transfer_continuous_pair r).comp (continuous_id.prodMk continuous_const))

private def traceTerm (z : twoCocycles H MuTwo) (g h : G) (x : X) : MuTwo :=
  z.val (transfer r g x,transfer r h (g⁻¹ • x))

private theorem traceTerm_cocycle (z : twoCocycles H MuTwo) (g h j : G) (x : X) :
    traceTerm r z g h x + traceTerm r z (g*h) j x =
      traceTerm r z h j (g⁻¹ • x) + traceTerm r z g (h*j) x := by
  simpa only [traceTerm, transfer_mul, mul_inv_rev, mul_smul, smul_muTwo] using
    z.property (transfer r g x) (transfer r h (g⁻¹ • x)) (transfer r j (h⁻¹ • g⁻¹ • x))

def traceTwoCocycles : twoCocycles H MuTwo →+ twoCocycles G MuTwo where
  toFun z := ⟨⟨fun p => ∑ x, traceTerm r z p.1 p.2 x,by
    apply continuous_finsetSum
    intro x _
    exact z.val.continuous.comp (((transfer_continuous_pair r).comp
      (continuous_fst.prodMk continuous_const)).prodMk ((transfer_continuous_pair r).comp
        (continuous_snd.prodMk (continuous_fst.inv.smul continuous_const))))⟩,by
      intro g h j
      change (∑ x, traceTerm r z g h x) + (∑ x, traceTerm r z (g*h) j x) =
        (∑ x, traceTerm r z h j x) + ∑ x, traceTerm r z g (h*j) x
      rw [← Finset.sum_add_distrib]
      simp_rw [traceTerm_cocycle, Finset.sum_add_distrib]
      rw [show (∑ x, traceTerm r z h j (g⁻¹ • x)) = ∑ x, traceTerm r z h j x from
        Equiv.sum_comp (MulAction.toPerm g⁻¹) (traceTerm r z h j)]⟩
  map_zero' := by
    apply Subtype.ext; apply ContinuousMap.ext; rintro ⟨g,h⟩
    change (∑ _ : X, (0 : MuTwo)) = 0
    simp
  map_add' z w := by
    apply Subtype.ext; apply ContinuousMap.ext; rintro ⟨g,h⟩
    exact Finset.sum_add_distrib

theorem traceTwo_differential (u : C(H,MuTwo)) :
    traceTwoCocycles r (differential u) = differential (traceOne r u) := by
  apply Subtype.ext; apply ContinuousMap.ext; rintro ⟨g,h⟩
  change (∑ x, (u (transfer r g x) + u (transfer r h (g⁻¹ • x)) -
    u (transfer r g x * transfer r h (g⁻¹ • x)))) =
    (∑ x, u (transfer r g x)) + (∑ x, u (transfer r h x)) - ∑ x, u (transfer r (g*h) x)
  simp_rw [← transfer_mul]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [show (∑ x, u (transfer r h (g⁻¹ • x))) = ∑ x, u (transfer r h x) from
    Equiv.sum_comp (MulAction.toPerm g⁻¹) (fun x => u (transfer r h x))]

/-- Sum of the orbit translates, descended to continuous cohomology. -/
def stabilizerCorestriction : hTwo H MuTwo →+ hTwo G MuTwo :=
  QuotientAddGroup.map _ _ (traceTwoCocycles r) (by
    rintro z ⟨u,rfl⟩
    exact ⟨traceOne r u,(traceTwo_differential r u).symm⟩)

end
end Fpt.MilneTate
