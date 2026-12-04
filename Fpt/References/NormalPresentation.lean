import Fpt.References.LidlNiederreiter
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Perfect

/-! The primitive element furnished by the ordered normal basis also gives
the presentation by a monic irreducible polynomial used in §2.7. -/
namespace Fpt
noncomputable section

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [Finite L]
    [Algebra (ZMod p) L] [CharP L p]

theorem normalBasis_generates {m : ℕ} (β : L) (b : Module.Basis (Fin m) (ZMod p) L)
    (hb : ∀ j, b j ^ (p ^ (j : ℕ)) = β) :
    IntermediateField.adjoin (ZMod p) {β} = ⊤ := by
  let E := IntermediateField.adjoin (ZMod p) {β}
  let : Finite E := Finite.of_injective ((↑) : E → L) Subtype.val_injective
  let : CharP E p := E.val.toRingHom.charP E.val.injective p
  have hβ : β ∈ E := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have hB (j : Fin m) : b j ∈ E := by
    obtain ⟨z,hz⟩ := (PerfectRing.bijective_frobenius (R := E) (p := p^(j : ℕ))).surjective ⟨β,hβ⟩
    change z^(p^(j : ℕ)) = ⟨β,hβ⟩ at hz
    have he : (z : L)^(p^(j : ℕ)) = β := congrArg Subtype.val hz
    have hbij := (PerfectRing.bijective_frobenius (R := L) (p := p^(j : ℕ))).injective
    have hv : b j = (z : L) := hbij ((hb j).trans he.symm)
    exact hv ▸ z.property
  apply top_unique
  intro x _
  change x ∈ E
  rw [← b.sum_repr x]
  exact E.sum_mem (fun j _ => E.smul_mem (hB j))

/-- One β supplies normal coordinates, ordinary power coordinates, and the
embedding into any field containing a root of its minimal polynomial. -/
theorem exists_normal_presentation (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Finite L]
    [Algebra (ZMod p) L] [CharP L p] :
    ∃ (B : PowerBasis (ZMod p) L) (b : Module.Basis (Fin (Module.finrank (ZMod p) L)) (ZMod p) L),
      (∀ j, b j ^ (p ^ (j : ℕ)) = B.gen) ∧
      (minpoly (ZMod p) B.gen).Monic ∧ Irreducible (minpoly (ZMod p) B.gen) := by
  obtain ⟨β,b,hb⟩ := exists_inverseFrobeniusBasis (ZMod p) L
  simp only [ZMod.card] at hb
  have hi := (Algebra.IsAlgebraic.isAlgebraic β).isIntegral (K := ZMod p)
  let B := PowerBasis.ofAdjoinSimpleEqTop hi (normalBasis_generates β b hb)
  have hB : B.gen = β := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
  exact ⟨B,b,hB ▸ hb,hB ▸ minpoly.monic hi,hB ▸ minpoly.irreducible hi⟩

omit [Finite L] [CharP L p] in
theorem embeds_at_root (B : PowerBasis (ZMod p) L) {k : Type} [Field k] [Algebra (ZMod p) k]
    (b : k) (h : Polynomial.aeval b (minpoly (ZMod p) B.gen) = 0) :
    ∃ e : L →ₐ[ZMod p] k, e B.gen = b := ⟨B.lift b h,B.lift_gen b h⟩

end
end Fpt
