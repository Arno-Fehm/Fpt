import Fpt.Section03.General.ContinuousKummer
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Degree-one cohomology vanishing used in the Frobenius selection
argument. Averaging over a finite normal odd-order subgroup is carried
out on crossed homomorphisms themselves. -/
namespace Fpt.Kummer
noncomputable section

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]

/-- A fixed point for the affine cocycle action of a normal subgroup is
fixed by the whole group when the linear normal-subgroup invariants vanish. -/
theorem coboundary_of_affine_fixed (H : Subgroup G) [H.Normal]
    (noFixed : ∀ a : A, (∀ h : H, h.val • a = a) → a=0)
    (c : G → A) (coc : ∀ g h, c (g*h) = c g + g • c h)
    (a : A) (hs : ∀ h : H, c h.val+h.val • a=a) : ∃ b : A, ∀ g, c g=g • b-b := by
  let e (g : G) := c g+g • a-a
  have ec (g j : G) : e (g*j)=e g+g • e j := by
    simp only [e,coc,mul_smul,smul_sub,smul_add]
    abel
  have eh (h : H) : e h.val = 0 := sub_eq_zero.mpr (hs h)
  have ev (g : G) : e g=0 := by
    apply noFixed
    intro h
    let j : H := ⟨g⁻¹*h.val*g,Subgroup.Normal.conj_mem' inferInstance h.val h.property g⟩
    have hg : h.val*g=g*j.val := by dsimp [j]; group
    have hh := congrArg e hg
    simpa only [ec,eh,smul_zero,zero_add,add_zero] using hh
  refine ⟨-a,fun g => ?_⟩
  have hg := ev g
  change c g+g • a-a=0 at hg
  rw [smul_neg,sub_neg_eq_add]
  abel_nf at hg ⊢
  exact sub_eq_zero.mp (by abel_nf; abel_nf at hg; exact hg)

theorem coboundary_of_odd_normal (H : Subgroup G) [H.Normal] [Finite H]
    (odd : Odd (Nat.card H)) (two : ∀ a : A, (2:ℕ) • a=0)
    (noFixed : ∀ a : A, (∀ h : H, h.val • a = a) → a=0)
    (c : G → A) (coc : ∀ g h, c (g*h) = c g + g • c h) :
    ∃ a : A, ∀ g, c g=g • a-a := by
  classical
  let := Fintype.ofFinite H
  let a := ∑ h : H, c h.val
  have card_smul (x : A) : Fintype.card H • x = x := by
    obtain ⟨n,hn⟩ := odd
    rw [←Nat.card_eq_fintype_card,hn,add_nsmul,one_nsmul,mul_nsmul,two,nsmul_zero,zero_add]
  have hs (h : H) : c h.val + h.val • a = a := by
    have hh := Equiv.sum_comp (Equiv.mulLeft h) (fun t : H => c t.val)
    change ∑ t : H, c (h.val*t.val) = a at hh
    simpa only [coc,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      card_smul,←Finset.smul_sum] using hh
  exact coboundary_of_affine_fixed H noFixed c coc a hs

end
end Fpt.Kummer
