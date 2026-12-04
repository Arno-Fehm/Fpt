import Fpt.References.MilneConstant.TatePolarizedQuotient

/-! The order of the finite subgroup selected by a rational Tate subspace. -/
namespace Fpt.MilneConstant.TatePolarizedLattice
open AddCommGroup
open scoped TensorProduct Pointwise
noncomputable section

variable {p : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A]
local notation "R" => ℤ_[p]
local notation "Q" => ℚ_[p]
local notation "T" => tateModule p A

/-- Evaluation at level n identifies the selected subgroup with the
intersection lattice modulo pⁿ. -/
theorem card_levelImage [Module.Finite R T] [Module.IsTorsionFree R T]
    (W : Submodule Q (Q ⊗[R] T)) (n : ℕ) :
    Nat.card (levelImage W n) = p ^ (n * Module.finrank Q W) := by
  let L := integralLattice W
  let f : L →+ A := ((AddSubgroup.torsionBy A ((p : ℤ)^n)).subtype.comp
    (tateModule.toTorsionBy p A n)).comp L.toAddSubgroup.subtype
  have hr : f.range = levelImage W n := by
    ext x
    exact ⟨fun ⟨v,h⟩ => ⟨v.val,v.property,h⟩, fun ⟨v,hv,h⟩ => ⟨⟨v,hv⟩,h⟩⟩
  let P := (p : R)^n • (⊤ : Submodule R L)
  have hk : f.ker = P.toAddSubgroup := by
    ext x
    change (x.val.val n = 0) ↔ x ∈ (p : R)^n • (⊤ : Submodule R L)
    rw [Submodule.mem_smul_pointwise_iff_exists]
    have eval : x.val.val n = 0 ↔ x.val ∈ (p : R)^n • (⊤ : Submodule R T) := by
      change _ ↔ x.val ∈ ((p : R)^n • (⊤ : Submodule R T)).toAddSubgroup
      rw [← tateModule.ker_toTorsionBy, AddMonoidHom.mem_ker]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [eval, Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨v, _, h⟩
      have hp : (p : R) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      have hv : v ∈ L := mem_integralLattice_of_smul W
        (pow_ne_zero n hp) (h.symm ▸ x.property)
      exact ⟨⟨v,hv⟩, trivial, Subtype.ext h⟩
    · rintro ⟨v, _, h⟩
      exact ⟨v.val, trivial, congrArg Subtype.val h⟩
  have : Module.Free R L := Module.free_of_finite_type_torsion_free'
  rw [← hr, ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv, hk]
  exact (card_quotient_scaled_top (p := p) L n).trans
    (congrArg (fun r => p ^ (n * r)) (finrank_integralLattice W))

end
end Fpt.MilneConstant.TatePolarizedLattice
