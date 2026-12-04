import Fpt.Section02.PowerGeometry

/-! Definition 2.11. The place normalization used by the arithmetic
interpretation is equivalent to a simple zero on the separating root. -/
namespace Fpt.Arithmetic
noncomputable section
variable {p Q : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]

theorem marked_iff_simple_zero {u : RatFunc k} {d : ℕ} {P : Place k} (hQ : 1<Q) :
    Marked p Q u d P ↔ ∃ v : RatFunc k, v^(p^d)=u ∧ ¬HasRootAtDepth p v 1 ∧
      P.val (g Q v)=WithZero.exp (-1 : ℤ) := by
  have he : WithZero.exp (-(p^d : ℕ) : ℤ) = WithZero.exp (-1 : ℤ)^(p^d) := by
    rw [← WithZero.exp_nsmul]
    congr 1
    simp
  constructor
  · intro h
    obtain ⟨v,hv,hs⟩ := h.separating
    refine ⟨v,hv,hs,(pow_left_inj₀ zero_le zero_le (pow_ne_zero d hp.out.ne_zero)).mp ?_⟩
    rw [← map_pow,← g_frob (p := p),hv,h.value,he]
  · rintro ⟨v,rfl,hs,hg⟩
    have hr : P.Regular (Power.base Q false v) := by
      simpa only [Power.base,Bool.false_eq_true,ite_false,add_zero,Place.Regular,hg,
        WithZero.exp_le_one_iff] using (show (-1 : ℤ) ≤ 0 by decide)
    have hv := Power.regular_parameter_of_base hQ false hr
    refine ⟨⟨v,rfl⟩,?_,?_,v,rfl,hs⟩
    · change P.val (v^(p^d)) ≤ 1
      rw [map_pow]
      exact pow_le_one₀ zero_le hv
    · rw [g_frob (p := p),map_pow,hg,he]

end
end Fpt.Arithmetic
