import Fpt.References.MilneConstant.MixedEllipticGraph
import Fpt.References.MilneConstant.PolarizedIsogenyImage

/-! A bounded-model operator whose projected image is the desired mixed graph. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.MonObj AlgebraicGeometry Fpt.CharThree Fpt.EllipticReduction ShaTate
open MonoidalCategory CartesianMonoidalCategory AddCommGroup
open scoped TensorProduct
noncomputable section
set_option quotPrecheck false
variable {k K : Type} [Field k] [CharP k 3] [Fintype k] [Algebra (ZMod 3) k]
    [Field K] [CharP K 3] [Algebra k K] [IsAlgClosed K] [IsSepClosure k K]
local notation "E₀" => Over.mk (constantModel k).projModelOver
local notation "Q" => ℚ_[2]
local notation "R" => ℤ_[2]
local notation "V(" X ")" => (Q ⊗[R] T (Gp (K := K) X))
private local instance ellipticImageCurve : (constantModel k).IsElliptic := shortModel_elliptic one_ne_zero
private local instance ellipticImageAbelian : IsAbelianVariety E₀ := constantProjectiveIsAbelian

omit [CharP k 3] [Fintype k] [Algebra (ZMod 3) k] [CharP K 3] [IsAlgClosed K] [IsSepClosure k K] in
theorem baseChange_mem_rationalTateSpan_of_algebraicTateSpan (Z : Over (Spec (.of k)))
    [GrpObj Z] [IsAbelianVariety Z] (g : Module.End R (T (Gp (K := K) Z)))
    (hg : g ∈ algebraicTateSpan (K := K) Z) : g.baseChange Q ∈ rationalTateSpan Z Z := by
  induction hg using Submodule.span_induction with
  | mem g h =>
    obtain ⟨f,hf,rfl⟩ := h
    exact Submodule.subset_span ⟨f,hf,rfl⟩
  | zero => simp
  | add g h _ _ hg hh => simpa only [LinearMap.baseChange_add] using (rationalTateSpan Z Z).add_mem hg hh
  | smul a g _ hg =>
    rw [LinearMap.baseChange_smul]
    exact (rationalTateSpan (K := K) Z Z).smul_of_tower_mem a hg

private local instance ellipticImageProduct (J : Over (Spec (.of k))) [GrpObj J] [IsAbelianVariety J] :
    IsAbelianVariety (E₀ ⊗ J) := product_abelian E₀ J

set_option maxHeartbeats 900000 in
theorem mixed_elliptic_of_projected_image (Z J : Over (Spec (.of k)))
    [GrpObj Z] [IsAbelianVariety Z] [GrpObj J] [IsAbelianVariety J]
    (u : V(E₀) →ₗ[Q] V(J)) (D : Submodule Q V(Z)) (p : V(Z) →ₗ[Q] V(E₀ ⊗ J))
    (hp : p ∈ rationalTateSpan Z (E₀ ⊗ J))
    (im : D.map p = u.graph.comap (rationalProductTateEquiv (K := K)).toLinearMap)
    (realized : ∃ g ∈ algebraicTateSpan (K := K) Z, LinearMap.range (g.baseChange Q) = D) :
    u ∈ rationalTateSpan E₀ J := by
  obtain ⟨g,hg,rfl⟩ := realized
  let e := rationalProductTateEquiv (K := K) (A := E₀) (B := J)
  let v := p.comp (g.baseChange Q)
  have hv : v ∈ rationalTateSpan Z (E₀ ⊗ J) :=
    comp_mem_rationalTateSpan (baseChange_mem_rationalTateSpan_of_algebraicTateSpan Z g hg) hp
  have hr : LinearMap.range v = u.graph.comap e.toLinearMap := by
    rw [LinearMap.range_comp]
    exact im
  let a := rationalGeometricPointMap (K := K) (fst E₀ J)
  let b := rationalGeometricPointMap (K := K) (snd E₀ J)
  apply mixed_elliptic_graph_recovery (k := k) (K := K) Z J (a.comp v) (b.comp v) u
  · exact comp_mem_rationalTateSpan hv (Submodule.subset_span ⟨fst E₀ J,inferInstance,rfl⟩)
  · exact comp_mem_rationalTateSpan hv (Submodule.subset_span ⟨snd E₀ J,inferInstance,rfl⟩)
  · intro x
    have mem : e.symm (x,u x) ∈ LinearMap.range v := by
      rw [hr]
      change (e (e.symm (x,u x))).2 = u (e (e.symm (x,u x))).1
      rw [e.apply_symm_apply]
    obtain ⟨z,hz⟩ := mem
    refine ⟨z,?_⟩
    change a (v z) = x
    rw [hz,← rationalProductTateEquiv_fst]
    exact congrArg Prod.fst (e.apply_symm_apply (x,u x))
  · intro z
    have mem := hr ▸ (LinearMap.mem_range_self v z)
    change (e (v z)).2 = u (e (v z)).1 at mem
    change b (v z) = u (a (v z))
    dsimp only [b,a]
    exact ((rationalProductTateEquiv_snd (K := K) (A := E₀) (B := J) (v z)).symm.trans mem).trans
      (congrArg u (rationalProductTateEquiv_fst (K := K) (A := E₀) (B := J) (v z)))

end
end Fpt.MilneConstant.TateGraph
