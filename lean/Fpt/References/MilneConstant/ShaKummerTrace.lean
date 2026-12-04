import Fpt.Section03.General.FiniteRestriction
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Trace a Kummer division from a finite extension. Subtracting the
crossed homomorphism from each conjugate gives the same geometric
coboundary on every summand. -/
namespace Fpt.MilneConstant.ShaTate
open Fpt.Kummer
noncomputable section

variable {G A : Type*} [Group G] [TopologicalSpace G] [AddCommGroup A]
  [TopologicalSpace A] [IsTopologicalAddGroup A] [DistribMulAction G A] [ContinuousSMul G A]

theorem trace_geometric_division (H N : Subgroup G) [H.Normal] [Finite (G ⧸ N)]
    (z : cocycles G A) (m : ℤ) (tors : ∀ g, m • z.val g = 0)
    (P : A) (fixed : ∀ n : N, n.val • (m • P) = m • P)
    (realizes : ∀ h : H, z.val h.val = h.val • P - P) :
    ∃ Q : A, (∀ g : G, g • (m • Q) = m • Q) ∧
      ∀ h : H, N.index • z.val h.val = h.val • Q - Q := by
  classical
  let : Fintype (G ⧸ N) := Fintype.ofFinite _
  let summand (g : G) := g • P - z.val g
  have mult (g : G) : m • summand g = g • (m • P) := by
    dsimp only [summand]
    rw [zsmul_sub, tors, sub_zero, smul_comm]
  have geometric (h : H) (g : G) : h.val • summand g - summand g = z.val h.val := by
    let b := g⁻¹ * h.val * g
    have hb : b ∈ H := by simpa [b] using Subgroup.Normal.conj_mem ‹H.Normal› h.val h.property g⁻¹
    have hg : h.val * g = g * b := by simp [b, ← mul_assoc]
    have coc := (z.property.2 h.val g).symm.trans ((congrArg z.val hg).trans (z.property.2 g b))
    have val := realizes ⟨b,hb⟩
    change z.val b = b • P - P at val
    rw [val, smul_sub, ← mul_smul, ← hg, mul_smul] at coc
    dsimp [summand]
    rw [smul_sub]
    rw [eq_sub_of_add_eq coc]
    abel
  let Q := ∑ t : G ⧸ N, summand t.out
  have value {a b : G} (eq : (a : G ⧸ N) = b) : a • (m • P) = b • (m • P) := by
    have u := fixed ⟨a⁻¹*b, QuotientGroup.eq.mp eq⟩
    simpa [← mul_smul] using (congrArg (fun x => a • x) u).symm
  refine ⟨Q, fun g => ?_, fun h => ?_⟩
  · have eq (t : G ⧸ N) : g • (t.out • (m • P)) = (g • t).out • (m • P) := by
      rw [← mul_smul]
      apply value
      rw [QuotientGroup.out_eq', ← smul_eq_mul, MulAction.Quotient.mk_smul_out]
    change g • (m • ∑ t : G ⧸ N, summand t.out) = m • ∑ t : G ⧸ N, summand t.out
    simp only [Finset.smul_sum, mult, eq]
    exact Equiv.sum_comp (MulAction.toPerm g) (fun t : G ⧸ N => t.out • (m • P))
  · change N.index • z.val h.val = h.val • (∑ t : G ⧸ N, summand t.out) - ∑ t : G ⧸ N, summand t.out
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    simp only [geometric, Finset.sum_const, Finset.card_univ, Subgroup.index_eq_card, Nat.card_eq_fintype_card]

end
end Fpt.MilneConstant.ShaTate
