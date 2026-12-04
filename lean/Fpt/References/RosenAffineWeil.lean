import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-! The point-count input for the affine twist, stated at the level
of finite-type algebras. Its bounds are uniform in the finite extension
of the field of definition. -/
namespace Fpt.Rosen
noncomputable section
open scoped TensorProduct

/-- The affine lower bound obtained by applying Hasse–Weil to a smooth
proper model and deleting its finite boundary. -/
def AffineWeilEstimates : Prop :=
  ∀ (E : Type) [Field E] [Finite E] (A : Type) [CommRing A] [IsDomain A]
    [Algebra E A] [Algebra.FiniteType E A],
    ringKrullDim A = 1 →
    (∀ (F : Type) [Field F] [Algebra E F], IsDomain (A ⊗[E] F)) →
    ∃ betti boundary : ℕ, ∀ (E' : Type) [Field E'] [Finite E'] [Algebra E E'],
      Nat.card E ^ Module.finrank E E' + 1 ≤
        Nat.card (A →ₐ[E] E') + betti * Nat.card E ^ (Module.finrank E E'/2+1) + boundary

/-- A finite-type algebra over a small field can be transported to the
same universe without changing its base changes or its point counts. -/
theorem affine_weil_estimates_apply (hw : AffineWeilEstimates)
    (E : Type) [Field E] [Finite E] (A : Type*) [CommRing A] [IsDomain A]
    [Algebra E A] [Algebra.FiniteType E A] (hdim : ringKrullDim A = 1)
    (geom : ∀ (F : Type) [Field F] [Algebra E F], IsDomain (A ⊗[E] F)) :
    ∃ betti boundary : ℕ, ∀ (E' : Type) [Field E'] [Finite E'] [Algebra E E'],
      Nat.card E ^ Module.finrank E E' + 1 ≤
        Nat.card (A →ₐ[E] E') + betti * Nat.card E ^ (Module.finrank E E'/2+1) + boundary := by
  obtain ⟨n, presentation, surjective⟩ :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType E A)
  let A₀ := MvPolynomial (Fin n) E ⧸ RingHom.ker presentation.toRingHom
  let e : A₀ ≃ₐ[E] A := Ideal.quotientKerAlgEquivOfSurjective surjective
  let : IsDomain A₀ := e.toRingEquiv.toMulEquiv.isDomain _
  let : Algebra.FiniteType E A₀ :=
    Algebra.FiniteType.of_surjective e.symm.toAlgHom e.symm.surjective
  have geom₀ (F : Type) [Field F] [Algebra E F] : IsDomain (A₀ ⊗[E] F) := by
    let : IsDomain (A ⊗[E] F) := geom F
    exact (Algebra.TensorProduct.congr e (AlgEquiv.refl : F ≃ₐ[E] F)).toRingEquiv.toMulEquiv.isDomain _
  obtain ⟨betti, boundary, count⟩ := hw E A₀ (e.toRingEquiv.ringKrullDim.trans hdim) geom₀
  refine ⟨betti, boundary, fun E' _ _ _ => ?_⟩
  let points : (A₀ →ₐ[E] E') ≃ (A →ₐ[E] E') :=
    { toFun := fun f => f.comp e.symm.toAlgHom
      invFun := fun f => f.comp e.toAlgHom
      left_inv := fun f => AlgHom.ext fun x => congrArg f (e.symm_apply_apply x)
      right_inv := fun f => AlgHom.ext fun x => congrArg f (e.apply_symm_apply x) }
  rw [← Nat.card_congr points]
  exact count E'

end
end Fpt.Rosen
