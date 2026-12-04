import Fpt.References.MilneConstant.ActualRationalTateMaps
import Fpt.References.MilneConstant.MixedRationalRows
import Fpt.References.MilneConstant.QuasiSectionCurveImage

/-! Recovering the algebraic mixed map from a dyadic graph with elliptic source. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.MonObj AlgebraicGeometry Fpt.CharThree Fpt.EllipticReduction ShaTate
open scoped TensorProduct
noncomputable section
set_option quotPrecheck false
variable {k K : Type} [Field k] [CharP k 3] [Fintype k] [Algebra (ZMod 3) k]
    [Field K] [Algebra k K]
local notation "E₀" => Over.mk (constantModel k).projModelOver
local notation "R" => ℤ_[2]
local notation "Q" => ℚ_[2]
local notation "V(" X ")" => (Q ⊗[R] T (Gp (K := K) X))
local notation "act(" f ")" => rationalGeometricPointMap (K := K) f
private local instance ellipticRecoveryCurve : (constantModel k).IsElliptic := shortModel_elliptic one_ne_zero
private local instance ellipticRecoveryAbelian : IsAbelianVariety E₀ := constantProjectiveIsAbelian

theorem mixed_elliptic_graph_recovery_of_rational_trace
    (Z J : Over (Spec (.of k))) [GrpObj Z] [IsAbelianVariety Z]
    [GrpObj J] [IsAbelianVariety J] [Module.Finite Q V(E₀)] [Nontrivial V(E₀)]
    (trace_rat : ∀ (s : E₀ ⟶ E₀) [IsMonHom s], ∃ c : ℚ,
      algebraMap ℚ Q c = LinearMap.trace Q V(E₀) act(s))
    (f : V(Z) →ₗ[Q] V(E₀)) (q : V(Z) →ₗ[Q] V(J)) (u : V(E₀) →ₗ[Q] V(J))
    (hf : f ∈ rationalTateSpan Z E₀) (hq : q ∈ rationalTateSpan Z J)
    (onto : Function.Surjective f) (graph : ∀ z, q z = u (f z)) :
    u ∈ rationalTateSpan E₀ J := by
  let e := rationalTateSpan (K := K) E₀ E₀
  have one : (1 : Module.End Q V(E₀)) ∈ e :=
    Submodule.subset_span ⟨𝟙 E₀,inferInstance,rationalPointMap_id E₀⟩
  let C := e.toSubalgebra one (fun _ _ ha hb => comp_mem_rationalTateSpan hb ha)
  let A := actualTateMaps (K := K) Z E₀
  let S := actualTateMaps (K := K) E₀ Z
  let H := rationalTateSpan (K := K) E₀ Z
  let incl (s : S) : H := ⟨s.val,Submodule.subset_span s.property⟩
  have rational (s : S) (v : V(Z) →ₗ[Q] V(E₀)) (hv : v ∈ A) :
      ∃ c : ℚ, algebraMap ℚ Q c = LinearMap.trace Q V(E₀) (v.comp (incl s).val) := by
    obtain ⟨b,hb,rfl⟩ := hv
    obtain ⟨g,hg,h⟩ := s.property
    change ∃ c : ℚ, _ = LinearMap.trace Q V(E₀) (act(b).comp s.val)
    rw [← h, ← rationalPointMap_comp]
    exact trace_rat _
  have sectioned (v : V(Z) →ₗ[Q] V(E₀)) (hv : v ∈ A) (hn : v ≠ 0) :
      ∃ (s : S) (c : Q), c ≠ 0 ∧ v.comp (incl s).val = c • LinearMap.id := by
    obtain ⟨b,hb,rfl⟩ := hv
    have nontriv : b ≠ 1 := by rintro rfl; exact hn rationalPointMap_one
    obtain ⟨c,g,hc,hg,eq⟩ := exists_quasiSection_of_nontrivial Z b nontriv
    exact ⟨⟨act(g),g,hg,rfl⟩,c,Int.cast_ne_zero.mpr hc,rationalPointMap_comp_scalar g b c eq⟩
  obtain ⟨x,_,eq⟩ := mixed_graph_of_actual_quasi_sections A C H.subtype incl rational sectioned
    f q u onto graph (fun a => comp_mem_rationalTateSpan hf a.property)
    (fun x => comp_mem_rationalTateSpan x.property hf)
  rw [eq]
  exact comp_mem_rationalTateSpan x.property hq

end
end Fpt.MilneConstant.TateGraph
