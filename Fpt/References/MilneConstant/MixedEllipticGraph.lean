import Fpt.References.MilneConstant.MixedEllipticGraphRecovery
import Fpt.References.MilneConstant.EllipticGroundTrace

/-! The elliptic-source case of algebraic graph recovery for Milne's argument. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.MonObj AlgebraicGeometry Fpt.CharThree Fpt.EllipticReduction ShaTate
open scoped TensorProduct
noncomputable section
set_option quotPrecheck false
variable {k K : Type} [Field k] [CharP k 3] [Fintype k] [Algebra (ZMod 3) k]
    [Field K] [CharP K 3] [Algebra k K] [IsSepClosed K]
local notation "E₀" => Over.mk (constantModel k).projModelOver
local notation "Q" => ℚ_[2]
local notation "V(" X ")" => (Q ⊗[ℤ_[2]] T (Gp (K := K) X))
private local instance ellipticGraphCurve : (constantModel k).IsElliptic := shortModel_elliptic one_ne_zero
private local instance ellipticGraphAbelian : IsAbelianVariety E₀ := constantProjectiveIsAbelian

set_option maxHeartbeats 600000 in
/-- Let a pair of dyadic linear combinations of actual homomorphisms from Z
map onto the graph of u. Then u is a dyadic linear combination of ground-field
homomorphisms from the fixed elliptic curve to J. -/
theorem mixed_elliptic_graph_recovery (Z J : Over (Spec (.of k)))
    [GrpObj Z] [IsAbelianVariety Z] [GrpObj J] [IsAbelianVariety J]
    (f : V(Z) →ₗ[Q] V(E₀)) (q : V(Z) →ₗ[Q] V(J)) (u : V(E₀) →ₗ[Q] V(J))
    (hf : f ∈ rationalTateSpan Z E₀) (hq : q ∈ rationalTateSpan Z J)
    (onto : Function.Surjective f) (graph : ∀ z, q z = u (f z)) :
    u ∈ rationalTateSpan E₀ J := by
  obtain ⟨b⟩ := constant_elliptic_rational_basis (k := k) (K := K)
  have : Module.Finite Q V(E₀) := Module.Finite.of_basis b
  have : Nontrivial V(E₀) := ⟨⟨b 0,0,b.ne_zero 0⟩⟩
  have tr (s : E₀ ⟶ E₀) [IsMonHom s] := rational_trace_actual_constant_elliptic (k := k) (K := K) s
  exact mixed_elliptic_graph_recovery_of_rational_trace (k := k) (K := K) Z J
    (fun s _ => tr s) f q u hf hq onto graph

end
end Fpt.MilneConstant.TateGraph
