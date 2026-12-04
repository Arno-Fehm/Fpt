import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Finite.Basic

/-! At the closed point defined by a monic irreducible polynomial,
the norm of a polynomial residue is its resultant with the point polynomial. -/

namespace Fpt.BrauerReciprocity
open Polynomial
noncomputable section
variable {k : Type*} [Field k]

private theorem product_roots {L : Type*} [Field L] (m : Multiset L) (nd : m.Nodup)
    (f : L → L) [ft : Fintype {x // x ∈ m}] :
    (∏ x : {x // x ∈ m}, f x.val) = (m.map f).prod := by
  classical
  let t : Finset L := ⟨m,nd⟩
  let e : {x // x ∈ m} ≃ t := Equiv.refl _
  apply (Fintype.prod_equiv e (fun x => f x.val) (fun x => f x.val) (fun _ => rfl)).trans
  change (∏ x : t, f x.val) = _
  rw [Finset.prod_coe_sort]
  rfl

theorem norm_residue_eq_resultant [Finite k] (p q : k[X]) (hp : p.Monic) [Fact (Irreducible p)]
    (sep : p.Separable) : Algebra.norm k (AdjoinRoot.mk p q) = resultant p q := by
  classical
  let L := AlgebraicClosure k
  let i := algebraMap k L
  let R := AdjoinRoot p
  let : FiniteDimensional k R := (AdjoinRoot.powerBasis hp.ne_zero).finite
  let : Algebra.IsSeparable k R := inferInstance
  let e := AdjoinRoot.equiv L k p hp.ne_zero
  let roots := p.aroots L
  let : Fintype {x // x ∈ roots} := Fintype.ofEquiv _ e
  have norms := Algebra.norm_eq_prod_embeddings (K:=k) (L:=R) (E:=L) (AdjoinRoot.mk p q)
  apply i.injective
  change algebraMap k L (Algebra.norm k (AdjoinRoot.mk p q)) = i (resultant p q)
  rw [norms,← resultant_map_map]
  rw [← natDegree_map_eq_of_injective i.injective p,
    resultant_eq_prod_eval _ _ _ (by rw [natDegree_map_eq_of_injective i.injective])
      (IsAlgClosed.splits _), (hp.map i).leadingCoeff,one_pow,one_mul]
  apply (Fintype.prod_equiv e (fun σ => σ (AdjoinRoot.mk p q))
    (fun x => (q.map i).eval x.val) ?_).trans
  · exact @product_roots L _ (p.aroots L) (nodup_roots sep.map) (fun x => (q.map i).eval x) _
  · intro σ
    change σ (AdjoinRoot.mk p q)=(q.map i).eval (σ (AdjoinRoot.root p))
    rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply, eval_map_algebraMap]

end
end Fpt.BrauerReciprocity
