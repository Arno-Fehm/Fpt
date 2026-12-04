import Fpt.References.RosenPrimitiveCoordinates
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Geometric Frobenius-twisted points of an affine model of a function
field. A sufficiently numerous set gives a prime ideal of the model
with the prescribed arithmetic Frobenius, over a monic irreducible
polynomial of the full degree. -/
namespace Fpt.Rosen
noncomputable section
open Polynomial
variable (k E Ω B : Type*) [Field k] [Field E] [Field Ω] [CommRing B]
  [Algebra k E] [Algebra E Ω] [Algebra k Ω] [IsScalarTower k E Ω]
  [Algebra k B] [Algebra (Polynomial k) B] [IsScalarTower k (Polynomial k) B]

/-- A geometric point above an element of E, fixed by the indicated
semilinear Frobenius. The equation is imposed on the coordinate algebra. -/
structure TwistedPoint (σ : B ≃ₐ[Polynomial k] B) where
  base : E
  point : B →ₐ[k] Ω
  above : point (algebraMap (Polynomial k) B X)=algebraMap E Ω base
  frobenius : ∀ z : B, point (σ z)=(point z)^(Nat.card E)

namespace TwistedPoint
variable {k E Ω B} {σ : B ≃ₐ[Polynomial k] B} (p : TwistedPoint k E Ω B σ)

theorem base_map : p.point.comp (IsScalarTower.toAlgHom k (Polynomial k) B) =
    (IsScalarTower.toAlgHom k E Ω).comp (aeval p.base) := by
  apply Polynomial.algHom_ext
  simpa only [AlgHom.comp_apply,IsScalarTower.coe_toAlgHom',aeval_X] using p.above

theorem eval_base (f : Polynomial k) :
    p.point (algebraMap (Polynomial k) B f)=algebraMap E Ω ((aeval p.base) f) :=
  DFunLike.congr_fun p.base_map f

/-- The prime attached to a twisted point is the kernel of evaluation.
Its contraction and Frobenius congruence are proved explicitly. -/
theorem prime [Finite k] [Finite E] (full : (minpoly k p.base).natDegree=Module.finrank k E) :
    ∃ M : Ideal B, M.IsPrime ∧ M.comap (algebraMap (Polynomial k) B)=Ideal.span {minpoly k p.base} ∧
      ∀ z : B, σ z-z^(Nat.card k^(minpoly k p.base).natDegree)∈M := by
  let := Fintype.ofFinite k
  let := Fintype.ofFinite E
  let M := RingHom.ker p.point.toRingHom
  refine ⟨M,RingHom.ker_isPrime _,?_,?_⟩
  · ext f
    change p.point (algebraMap (Polynomial k) B f)=0 ↔ _
    rw [p.eval_base,Ideal.mem_span_singleton]
    constructor
    · intro h
      exact minpoly.dvd k p.base ((algebraMap E Ω).injective (h.trans (map_zero _).symm))
    · rintro ⟨d,rfl⟩
      rw [map_mul,minpoly.aeval,zero_mul,map_zero]
  · intro z
    change p.point (σ z-z^(Nat.card k^(minpoly k p.base).natDegree))=0
    rw [map_sub,p.frobenius,map_pow,full]
    have q : Nat.card k^Module.finrank k E=Nat.card E := by
      rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=k) (V:=E)]
    rw [q,sub_self]

end TwistedPoint

variable {k E Ω B} [Finite k] [Finite E] [DecidableEq E] {σ : B ≃ₐ[Polynomial k] B}

/-- A point-count criterion for a prescribed Frobenius at a good prime.
The loss accounts for all coordinates in proper subfields and all zeros
of the bad reduction polynomial. -/
theorem prime_from_twisted_count (S : Finset (TwistedPoint k E Ω B σ)) (D : ℕ)
    (bad : Polynomial k) (hb : bad≠0)
    (fibers : ∀ a : E, (S.filter (fun p : TwistedPoint k E Ω B σ => p.base=a)).card ≤ D)
    (many : (((Module.finrank k E/2+1)*(Nat.card k)^(Module.finrank k E/2))+bad.natDegree)*D < S.card) :
    ∃ (P : Polynomial k) (M : Ideal B), P.Monic ∧ Irreducible P ∧
      P.natDegree=Module.finrank k E ∧ ¬P∣bad ∧ M.IsPrime ∧
      M.comap (algebraMap (Polynomial k) B)=Ideal.span {P} ∧
      ∀ z : B, σ z-z^(Nat.card k^P.natDegree)∈M := by
  classical
  let n := Module.finrank k E
  let q := Nat.card k
  let b := bad.map (algebraMap k E)
  let exc := exceptionalCoordinates E q n ∪ b.roots.toFinset
  have bdeg : b.natDegree=bad.natDegree := natDegree_map_eq_of_injective (algebraMap k E).injective _
  have cap : exc.card≤(n/2+1)*q^(n/2)+bad.natDegree := (Finset.card_union_le _ _).trans
    (Nat.add_le_add (exceptionalCoordinates_bound E Nat.card_pos)
      ((Multiset.toFinset_card_le _).trans ((card_roots' b).trans bdeg.le)))
  obtain ⟨p,hp,hp'⟩ : ∃ p ∈ S, p.base∉exc := by
    by_contra! h
    have small : S.card≤exc.card*D := by
      rw [Finset.card_eq_sum_card_fiberwise (f:=TwistedPoint.base) h]
      calc
        _ ≤ ∑ _a ∈ exc, D := Finset.sum_le_sum (fun a _ => fibers a)
        _ = exc.card*D := by simp
    exact Nat.not_lt_of_ge (small.trans (Nat.mul_le_mul_right _ cap)) many
  have aok : p.base∉exceptionalCoordinates E q n ∧ p.base∉b.roots.toFinset := by simpa [exc] using hp'
  have full : (minpoly k p.base).natDegree=n := by
    by_contra h
    exact aok.1 (nonprimitive_coordinate p.base h)
  have good : ¬minpoly k p.base∣bad := by
    rintro ⟨w,hw⟩
    apply aok.2
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots (Polynomial.map_ne_zero hb)).mpr
    change (bad.map (algebraMap k E)).eval p.base=0
    rw [eval_map,←aeval_def,hw,map_mul,minpoly.aeval,zero_mul]
  obtain ⟨M,hM,hcontr,cong⟩ := p.prime full
  exact ⟨_,M,minpoly.monic (IsIntegral.of_finite k p.base),minpoly.irreducible (IsIntegral.of_finite k p.base),
    full,good,hM,hcontr,cong⟩

end
end Fpt.Rosen
