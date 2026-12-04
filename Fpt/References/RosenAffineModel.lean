import Fpt.References.RosenPrimeArithmetic

/-! The integral model and its fraction field over the full constants. -/
namespace Fpt.Rosen
noncomputable section
open Polynomial

variable (k L : Type*) [Field k] [Field L] [Algebra (RatFunc k) L]
  [Algebra (Polynomial k) L] [IsScalarTower (Polynomial k) (RatFunc k) L]
  [Algebra k L] [IsScalarTower k (RatFunc k) L]

/-- The inclusion of the integral model respects its full constant field. -/
def integralModelInclusion :
    let := constants_tower k L
    letI := (constantToIntegral k L).toAlgebra
    IntegralModel k L →ₐ[algebraicClosure k L] L := by
  let : IsScalarTower k k[X] L := constants_tower k L
  let : Algebra (algebraicClosure k L) (IntegralModel k L) := (constantToIntegral k L).toAlgebra
  exact ⟨(IntegralModel k L).val.toRingHom, fun _ => rfl⟩

omit [Algebra (RatFunc k) L] [Algebra k[X] L]
  [IsScalarTower k[X] (RatFunc k) L] [IsScalarTower k (RatFunc k) L] in
/-- The full constants are relatively algebraically closed in the function field. -/
theorem fullConstants_closed (a : L) (h : IsAlgebraic (algebraicClosure k L) a) :
    a ∈ Set.range (algebraMap (algebraicClosure k L) L) := by
  by_contra missing
  have tr : Transcendental k a := fun alg =>
    missing ⟨⟨a, mem_algebraicClosure_iff.2 alg⟩, rfl⟩
  exact (tr.extendScalars (algebraicClosure k L)) h

end
end Fpt.Rosen
