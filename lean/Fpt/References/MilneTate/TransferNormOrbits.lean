import Fpt.References.MilneLocalEuler.ShapiroGalois
import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.SeparableNormProduct

/-! Products of conjugates indexed by a finite transitive Galois set
are norms from the field fixed by one point stabilizer. -/
namespace Fpt.MilneTate
open Fpt.MilneLocalEuler.Shapiro MulAction
noncomputable section
variable {K S X : Type*} [Field K] [Field S] [Algebra K S] [IsGalois K S] [IsSepClosed S]
  [MulAction Gal(S/K) X] [TopologicalSpace X] [DiscreteTopology X]
  [ContinuousSMul Gal(S/K) X] [Fintype X] (r : X)
local notation "G" => Gal(S/K)
local notation "H" => stabilizer G r
local notation "L" => IntermediateField.fixedField H

private theorem subgroup_fixed : (L).fixingSubgroup = H :=
  InfiniteGalois.fixingSubgroup_fixedField
    (⟨H,(H).isClosed_of_isOpen (stabilizer_isOpen G r)⟩ : ClosedSubgroup G)

/-- The degree of the field of a point in a transitive orbit is its
orbit cardinality. -/
theorem orbit_field_degree [IsPretransitive G X] : Module.finrank K L = Nat.card X := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index,subgroup_fixed r]
  exact MulAction.index_stabilizer_of_transitive G r

private theorem orbit_embeddings_bijective (t : X → G) (ht : ∀ x, t x • r = x) :
    Function.Bijective (fun x => (t x).toAlgHom.comp (L).val) := by
  have compare (σ τ : G) : σ.toAlgHom.comp (L).val = τ.toAlgHom.comp (L).val ↔
      σ • r = τ • r := by
    have eq1 : σ.toAlgHom.comp (L).val = τ.toAlgHom.comp (L).val ↔ σ⁻¹ * τ ∈ (L).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      constructor
      · intro e a ha
        have h := DFunLike.congr_fun e (⟨a,ha⟩ : L)
        change σ a = τ a at h
        change σ.symm (τ a) = a
        rw [← h,σ.symm_apply_apply]
      · intro e
        apply AlgHom.ext
        intro a
        have h := e a.val a.property
        change σ.symm (τ (a:S)) = (a:S) at h
        exact (σ.symm_apply_eq.mp h).symm
    rw [eq1,subgroup_fixed r]
    change (σ⁻¹ * τ) • r = r ↔ _
    rw [mul_smul,inv_smul_eq_iff]
    exact eq_comm
  constructor
  · intro x y he
    simpa only [ht] using (compare (t x) (t y)).mp he
  · intro f
    let φ := f.liftNormal S
    let σ := AlgEquiv.ofBijective φ (AlgHom.normal_bijective K S S φ)
    have e : σ.toAlgHom.comp (L).val = f := AlgHom.ext fun a => f.liftNormal_commutes S a
    exact ⟨σ • r,((compare _ _).mpr (ht _)).trans e⟩

/-- The orbit product is the ordinary field norm, also for a nonnormal
stabilizer field. -/
theorem norm_eq_prod_orbit (t : X → G) (ht : ∀ x, t x • r = x) (a : L) :
    algebraMap K S (Algebra.norm K a) = ∏ x, t x (a:S) := by
  classical
  let : FiniteDimensional K L := finite_fixedField H (stabilizer_isOpen G r)
  let : Fintype (L →ₐ[K] S) := PowerBasis.AlgHom.fintype (Field.powerBasisOfFiniteOfSeparable K L)
  let e := Equiv.ofBijective (fun x => (t x).toAlgHom.comp (L).val) (orbit_embeddings_bijective r t ht)
  rw [LocalClassFieldTheory.algebraMap_norm_eq_prod_embeddings_of_isSepClosed K S L a]
  exact (Fintype.prod_equiv e (fun x => t x (a:S)) (fun σ => σ a) (fun _ => rfl)).symm

end
end Fpt.MilneTate
