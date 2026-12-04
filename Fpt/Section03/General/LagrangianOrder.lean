import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Self-orthogonality under a perfect finite-dimensional pairing makes
the order of the ambient space the square of the subspace's order. -/
namespace Fpt.Selmer
noncomputable section
open Module

theorem finrank_self_orthogonal {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (B : V →ₗ[F] V →ₗ[F] F) (hb : Function.Bijective B)
    (W : Submodule F V) (hw : ∀ y, (∀ z∈W, B y z=0) ↔ y∈W) :
    finrank F W + finrank F W=finrank F V := by
  let f : V →ₗ[F] Module.Dual F W := W.dualRestrict.comp B
  have sur : Function.Surjective f := Subspace.dualRestrict_surjective.comp hb.surjective
  have ker : f.ker=W := by
    ext y
    change f y=0 ↔ y∈W
    rw [←hw]
    constructor
    · exact fun h z hz => DFunLike.congr_fun h ⟨z,hz⟩
    · intro h
      ext z
      exact h z.val z.property
  have dim := f.finrank_range_add_finrank_ker
  rw [ker,LinearMap.range_eq_top.mpr sur,finrank_top,Subspace.dual_finrank_eq] at dim
  exact dim

end
end Fpt.Selmer
