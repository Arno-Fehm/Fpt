import Fpt.References.MilneConstant.TateGraphRecovery
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! A trace criterion for the rational endomorphism algebra and its scalar extensions. -/
namespace Fpt.MilneConstant.TateGraph
noncomputable section
variable {k A V : Type*} [Field k] [Ring A] [Algebra k A]
  [AddCommGroup V] [Module k V] (ρ : A →ₐ[k] Module.End k V)

def actionTraceForm : LinearMap.BilinForm k A :=
  (LinearMap.mul k A).compr₂ ((LinearMap.trace k V).comp ρ.toLinearMap)

theorem actionTraceForm_apply (x y : A) :
    actionTraceForm ρ x y = LinearMap.trace k V (ρ (x*y)) := rfl

/-- In characteristic zero the trace of a nonzero idempotent on a finite
space cannot vanish. An inner inverse supplies such an idempotent in
each nonzero principal ideal. -/
theorem actionTraceForm_nondegenerate [CharZero k] [Module.Finite k V]
    [IsSemisimpleRing A] (faithful : Function.Injective ρ) :
    (actionTraceForm ρ).Nondegenerate := by
  have left (x : A) (hx : ∀ y, actionTraceForm ρ x y = 0) : x = 0 := by
    obtain ⟨b,hb⟩ := inner_inverse x
    have id : IsIdempotentElem (ρ (x*b)) := by
      change ρ (x*b) * ρ (x*b) = ρ (x*b)
      rw [← map_mul, ← mul_assoc, hb]
    have zero := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero id (hx b)
    have eq : x*b = 0 := faithful (zero.trans (map_zero ρ).symm)
    simpa [eq] using hb.symm
  refine ⟨left, ?_⟩
  intro y hy
  apply left y
  intro x
  rw [actionTraceForm_apply, map_mul, Module.End.mul_eq_comp,
    LinearMap.trace_comp_comm' (ρ x) (ρ y)]
  simpa only [actionTraceForm_apply, map_mul, Module.End.mul_eq_comp] using hy x

/-- A nilpotent Jacobson radical pairs trivially with the entire algebra.
Thus left nondegeneracy of the trace form on a finite algebra implies semisimplicity. -/
theorem semisimple_of_actionTraceForm [Module.Finite k A]
    (nondeg : (actionTraceForm ρ).Nondegenerate) : IsSemisimpleRing A := by
  let : IsArtinianRing A := isArtinian_of_tower k (inferInstance : IsArtinian k A)
  apply IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
  apply bot_unique
  intro x hx
  apply nondeg.1 x
  intro y
  obtain ⟨n,hn⟩ := IsSemiprimaryRing.isNilpotent (R := A)
  have mem := Ideal.pow_mem_pow ((Ring.jacobson A).mul_mem_right y hx) n
  have nil : IsNilpotent (x*y) := ⟨n, by simpa [hn] using mem⟩
  exact isNilpotent_iff_eq_zero.mp
    (LinearMap.isNilpotent_trace_of_isNilpotent (nil.map ρ))

end
end Fpt.MilneConstant.TateGraph
