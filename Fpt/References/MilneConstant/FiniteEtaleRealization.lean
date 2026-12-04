import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldFunctoriality
import Mathlib.CategoryTheory.Galois.Full

/-! Descent of maps on geometric points of finite étale schemes to
morphisms over the ground field. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
universe u
noncomputable section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsSepClosure k K] [IsSepClosed K]
variable {X Y : FiniteEtale (Spec (.of k))}

private theorem realizes_fiber_map (f : (fib k K).obj X → (fib k K).obj Y)
    (eqv : ∀ (σ : K ≃ₐ[k] K) x, f (σ • x)=σ • f x) :
    ∃ h : X ⟶ Y, ∀ x, (fib k K).map h x=f x := by
  let F := fib k K
  let a : (functorToAction F).obj X ⟶ (functorToAction F).obj Y := {
    hom := FintypeCat.homMk f
    comm := fun g => by
      obtain ⟨σ,rfl⟩ := (absoluteGaloisToFiberAutMulEquiv k K inferInstance).surjective g
      ext x
      exact eqv σ x }
  refine ⟨(functorToAction F).preimage a,fun x => ?_⟩
  exact congrArg (fun h : (functorToAction F).obj X ⟶ (functorToAction F).obj Y => h.hom x)
    ((functorToAction F).map_preimage a)

/-- Every equivariant function on the points of two finite étale
`k`-schemes over a separable closure is induced by a `k`-morphism. -/
theorem realizes_geometric_map (f : (Over.mk (ξ k K) ⟶ X.toComma) → (Over.mk (ξ k K) ⟶ Y.toComma))
    (eqv : ∀ (σ : K ≃ₐ[k] K) x, f (σ • x)=σ • f x) :
    ∃ h : X ⟶ Y, ∀ x, x ≫ h.hom=f x := by
  let ex := fiberObjEquivHom (ξ k K) X
  let ey := fiberObjEquivHom (ξ k K) Y
  let g (x) := ey.symm (f (ex x))
  have hg (σ : K ≃ₐ[k] K) (x : (fib k K).obj X) : g (σ • x)=σ • g x := by
    change ey.symm (f (ex (σ • x))) = σ • ey.symm (f (ex x))
    rw [algEquiv_smul_fiber_def, algEquiv_smul_fiber_def]
    change ey.symm (f (ex (ex.symm (σ • ex x))))=ey.symm (σ • ey (ey.symm (f (ex x))))
    rw [ex.apply_symm_apply,ey.apply_symm_apply,eqv]
  obtain ⟨h,hh⟩ := realizes_fiber_map g hg
  refine ⟨h,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := ex.surjective x
  change ex y ≫ h.hom=f (ex y)
  rw [fiberObjEquivHom_naturality,hh]
  exact ey.apply_symm_apply _

end
end Fpt.MilneConstant.TateGraph
