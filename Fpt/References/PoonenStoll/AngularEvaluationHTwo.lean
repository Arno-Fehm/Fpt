import Fpt.References.PoonenStoll.FunctionRestriction

/-! Evaluation of a function-valued Brauer class commutes with restriction
whenever the underlying evaluations on functions commute with scalar extension. -/

namespace Fpt.PoonenStoll.Brauer.FunctionTransport
open Fpt.PoonenStoll.Connecting
noncomputable section
variable {K L F M : Type*} [Field K] [Field L] [Field F] [Field M]
  [Algebra (SeparableClosure K) F] [Algebra (SeparableClosure L) M]
  [Algebra K L] [Algebra K (SeparableClosure L)] [IsScalarTower K L (SeparableClosure L)]
  {j : SeparableClosure K →ₐ[K] SeparableClosure L}
  {ρ : FunctionFieldAction K F} {η : FunctionFieldAction L M} (t : FunctionTransport j ρ η)
  (u : ρ.Functions →+ Scalars K) (v : η.Functions →+ Scalars L)
  (hu : ∀ (σ : Gal(SeparableClosure K/K)) f, u (σ • f) = σ • u f)
  (hv : ∀ (τ : Gal(SeparableClosure L/L)) f, v (τ • f) = τ • v f)

theorem evaluation_restriction (commutes : ∀ f, v (t.onFunctions f) = mapScalars j (u f))
    (x : hTwo Gal(SeparableClosure K/K) ρ.Functions) :
    mapHTwo (ContinuousMonoidHom.id _) v continuous_of_discreteTopology hv (t.onHTwo x) =
      restrictionWith j (mapHTwo (ContinuousMonoidHom.id _) u continuous_of_discreteTopology hu x) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective
    (differential : C(Gal(SeparableClosure K/K),ρ.Functions) →+ twoCocycles Gal(SeparableClosure K/K) ρ.Functions).range x
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  exact ContinuousMap.ext fun s => commutes (z.val (restrictAut j s.1, restrictAut j s.2))

end
end Fpt.PoonenStoll.Brauer.FunctionTransport
