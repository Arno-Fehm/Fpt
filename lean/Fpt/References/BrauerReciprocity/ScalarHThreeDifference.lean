import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Discrete
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.LocallyConstant.Algebra

/-! # The constant-field difference on the coinduced module

Twisting a coinduced function by the inverse of its argument makes it descend to the
quotient. Conjugation by a lift of Frobenius then becomes ordinary translation there. -/

open TauCeti

namespace Fpt.BrauerReciprocity

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M] (N : Subgroup G) [N.Normal]

private theorem inverse_smul_eq_of_mk_eq (f : DiscreteCoind G N M) {a b : G}
    (h : (QuotientGroup.mk a : G ⧸ N) = QuotientGroup.mk b) :
    a⁻¹ • f a = b⁻¹ • f b := by
  have hn : b * a⁻¹ ∈ N := (QuotientGroup.eq_one_iff _).mp (by
    change (QuotientGroup.mk' N) (b * a⁻¹) = 1
    change (QuotientGroup.mk' N) a = (QuotientGroup.mk' N) b at h
    rw [map_mul, map_inv, ← h, mul_inv_cancel])
  have hb : (⟨b * a⁻¹, hn⟩ : N).val * a = b := by simp
  have he := f.apply_mul (⟨b * a⁻¹, hn⟩ : N) a
  rw [hb] at he
  rw [he, Subgroup.smul_def, smul_smul]
  simp

/-- Inverse twist of a locally constant coinduced function. -/
def coindUntwist (f : DiscreteCoind G N M) : LocallyConstant (G ⧸ N) M := by
  let c (q : G ⧸ N) := (q.out : G)⁻¹ • f q.out
  have hc (g : G) : c (QuotientGroup.mk g) = g⁻¹ • f g :=
    inverse_smul_eq_of_mk_eq N f (QuotientGroup.out_eq' _)
  refine ⟨c, (IsLocallyConstant.iff_continuous _).mpr ?_⟩
  apply (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
  simp only [Function.comp_def, hc]
  exact continuous_inv.smul f.isLocallyConstant.continuous

@[simp] theorem coindUntwist_mk (f : DiscreteCoind G N M) (g : G) :
    coindUntwist N f (QuotientGroup.mk g) = g⁻¹ • f g :=
  inverse_smul_eq_of_mk_eq N f (b := g) (QuotientGroup.out_eq' _)

/-- Reconstruct a coinduced function from a function on the Galois quotient. -/
def coindTwist (c : LocallyConstant (G ⧸ N) M) : DiscreteCoind G N M :=
  DiscreteCoind.mk G N M (fun g ↦ g • c (QuotientGroup.mk g))
    ((IsLocallyConstant.iff_continuous _).mpr
      (continuous_id.smul (c.continuous.comp QuotientGroup.continuous_mk))) (fun n g ↦ by
    change (n.val * g) • c ((QuotientGroup.mk' N) (n.val * g)) =
      n.val • g • c ((QuotientGroup.mk' N) g)
    have hn : QuotientGroup.mk' N n.val = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
    rw [map_mul, hn, one_mul, mul_smul])

@[simp] theorem coindTwist_apply (c : LocallyConstant (G ⧸ N) M) (g : G) :
    coindTwist N c g = g • c (QuotientGroup.mk g) := rfl

/-- On underlying abelian groups the relative coinduction is the group of locally
constant functions on the quotient. -/
def coindUntwistEquiv : DiscreteCoind G N M ≃+ LocallyConstant (G ⧸ N) M where
  toFun := coindUntwist N
  invFun := coindTwist N
  left_inv f := DiscreteCoind.ext fun g ↦ by simp
  right_inv c := by
    ext q
    induction q using QuotientGroup.induction_on with
    | H g => simp
  map_add' f f' := by
    ext q
    induction q using QuotientGroup.induction_on with
    | H g => simp [smul_add]

/-- Under inverse twisting, the inclusion of the original module is the constant function. -/
@[simp] theorem coindUntwist_unit (m : M) :
    coindUntwist N (DiscreteCoind.unit G N M m) = LocallyConstant.const _ m := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H g => simp [DiscreteCoind.unit_apply]

private theorem normal_le_conj (s : G) : N ≤ N.map (MulAut.conj s).toMonoidHom := by
  intro n hn
  apply Subgroup.mem_map_equiv.mpr
  simpa [MulAut.conj_symm_apply, mul_assoc] using (inferInstance : N.Normal).conj_mem n hn s⁻¹

/-- Frobenius translation on the coinduced module. -/
def coindFrobenius (s : G) : DiscreteCoind G N M →+[G] DiscreteCoind G N M :=
  DiscreteCoind.conj N N M s (normal_le_conj N s)

theorem coindUntwist_frobenius (s : G) (f : DiscreteCoind G N M) (q : G ⧸ N) :
    coindUntwist N (coindFrobenius N s f) q =
      coindUntwist N f ((QuotientGroup.mk s)⁻¹ * q) := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    change _ = coindUntwist N f ((QuotientGroup.mk' N s)⁻¹ * QuotientGroup.mk' N g)
    rw [← map_inv, ← map_mul]
    change coindUntwist N (coindFrobenius N s f) (QuotientGroup.mk g) =
      coindUntwist N f (QuotientGroup.mk (s⁻¹ * g))
    rw [coindUntwist_mk, coindUntwist_mk]
    simp [coindFrobenius, smul_smul]

end
end Fpt.BrauerReciprocity
