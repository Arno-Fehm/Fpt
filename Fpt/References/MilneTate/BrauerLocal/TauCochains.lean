import Fpt.References.PoonenStoll.ContinuousHTwo
import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality

/-! TauCeti and Fpt use the same inhomogeneous continuous cocycles. Fpt bundles
continuity in the function and TauCeti includes it in the cocycle condition. -/
namespace Fpt.MilneTate.BrauerLocal
open Fpt.PoonenStoll.Connecting TauCeti.ContCohomology
noncomputable section
variable (G A : Type*) [Group G] [TopologicalSpace G] [ContinuousMul G]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [DistribMulAction G A] [ContinuousSMul G A]

def tauCocycles : twoCocycles G A ≃+ Z2 G A where
  toFun z := ⟨z.val, mem_Z2_iff.mpr ⟨z.val.continuous, fun g h t =>
    (add_comm _ _).trans (z.property g h t)⟩⟩
  invFun z := ⟨⟨z.val, (mem_Z2_iff.mp z.property).1⟩, fun g h t =>
    (add_comm _ _).trans ((mem_Z2_iff.mp z.property).2 g h t)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- In both cohomology groups a coboundary must have a continuous primitive. -/
def tauHTwo : hTwo G A ≃+ H2 G A := by
  apply QuotientAddGroup.congr _ _ (tauCocycles G A)
  ext z
  change (∃ w, w ∈ (differential : C(G,A) →+ twoCocycles G A).range ∧
    tauCocycles G A w = z) ↔ z.val ∈ B2 G A
  rw [mem_B2_iff']
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    refine ⟨f, f.continuous, fun g h => ?_⟩
    change g • f h - f (g * h) + f g = f g + g • f h - f (g * h)
    abel
  · rintro ⟨f, hf, he⟩
    let c : C(G,A) := ⟨f, hf⟩
    refine ⟨differential c, ⟨c, rfl⟩, Subtype.ext (funext fun ⟨g, h⟩ => ?_)⟩
    change f g + g • f h - f (g * h) = _
    rw [← he g h]
    abel

theorem tauHTwo_mk (z : twoCocycles G A) :
    tauHTwo G A (QuotientAddGroup.mk' _ z) = H2pi G A (tauCocycles G A z) := rfl

theorem tauHTwo_map {H B : Type*} [Group H] [TopologicalSpace H] [ContinuousMul H]
    [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    [DistribMulAction H B] [ContinuousSMul H B] (r : H →ₜ* G) (f : A →+ B)
    (hf : Continuous f) (he : ∀ (h : H) (a : A), f (r h • a) = h • f a) (x : hTwo G A) :
    tauHTwo H B (mapHTwo r f hf he x) =
      explicitMap2 G A H B r f hf he (tauHTwo G A x) := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  rfl

end
end Fpt.MilneTate.BrauerLocal
