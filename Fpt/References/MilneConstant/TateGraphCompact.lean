import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-! Compactness in Tate's graph argument. The preimages of a fixed
multiple of every graph vector are chosen along with the coefficients
of the approximating endomorphisms. -/
namespace Fpt.MilneConstant.TateGraph
noncomputable section
open Set

/-- In a compact family of maps with compact source, simultaneous
containment of the image in arbitrarily deep closed lattices and coverage
of a fixed set passes to a single limiting map. -/
theorem compact_graph_image {P V : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace V] [CompactSpace V] [T2Space V]
    (U : P → V → V) (continuous : Continuous (Function.uncurry U))
    (L : ℕ → Set V) (closed : ∀ n, IsClosed (L n)) (decreasing : Antitone L) (B : Set V)
    (approx : ∀ n, ∃ p, Set.range (U p)⊆L n ∧ B⊆Set.range (U p)) :
    ∃ p, Set.range (U p)⊆⋂ n, L n ∧ B⊆Set.range (U p) := by
  classical
  let Z := P × (B → V)
  let good (n : ℕ) : Set Z := {z | (∀ v, U z.1 v ∈ L n) ∧ ∀ b : B, U z.1 (z.2 b)=b.val}
  have cl (n : ℕ) : IsClosed (good n) := by
    change IsClosed ({z : Z | ∀ v, U z.1 v∈L n} ∩ {z : Z | ∀ b : B, U z.1 (z.2 b)=b.val})
    apply IsClosed.inter
    · rw [Set.setOf_forall]
      apply isClosed_iInter; intro v
      exact (closed n).preimage (continuous.comp (continuous_fst.prodMk continuous_const))
    · rw [Set.setOf_forall]
      apply isClosed_iInter; intro b
      exact isClosed_eq (continuous.comp (continuous_fst.prodMk ((continuous_apply b).comp continuous_snd))) continuous_const
  have nonempty (n : ℕ) : (good n).Nonempty := by
    obtain ⟨p,up,down⟩ := approx n
    choose w hw using fun b : B => down b.2
    exact ⟨(p,w),fun v => up ⟨v,rfl⟩,hw⟩
  have mono (n : ℕ) : good (n+1) ⊆ good n := fun z hz => ⟨fun v => decreasing (Nat.le_succ n) (hz.1 v),hz.2⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    good mono nonempty (cl 0).isCompact cl
  have h (n : ℕ) := Set.mem_iInter.mp hz n
  refine ⟨z.1,?_,?_⟩
  · rintro _ ⟨v,rfl⟩; exact Set.mem_iInter.mpr fun n => (h n).1 v
  · intro b hb; exact ⟨z.2 ⟨b,hb⟩,(h 0).2 ⟨b,hb⟩⟩

end
end Fpt.MilneConstant.TateGraph
