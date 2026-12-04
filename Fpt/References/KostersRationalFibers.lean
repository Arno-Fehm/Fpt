import Fpt.References.KostersTwist
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Finiteness.Quotient

/-! Rational places on a constant-field twist. At a rational place
of the fixed field the residue algebra of the constant extension
already contains as many independent constants as its entire degree.
It is therefore exactly that constant field. -/
namespace Fpt.Kosters
noncomputable section
open Ideal

variable {k T A B : Type*} [Field k] [Field T] [Finite T]
  [CommRing A] [CommRing B] [Algebra k A] [Algebra k T] [Algebra k B]
  [Algebra A B] [Algebra T B] [IsScalarTower k A B] [IsScalarTower k T B]

/-- The whole fiber at a maximal ideal has the generic rank of a finite
flat cover of a domain. This applies to integral models of a separable
function field extension. -/
theorem fiber_rank {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
    [Module.Finite R S] [Module.Flat R S] (p : Ideal R) [p.IsMaximal] :
    Module.finrank (R ⧸ p) (S ⧸ p.map (algebraMap R S))=Module.finrank R S := by
  classical
  let := Ideal.Quotient.field p
  let P : PrimeSpectrum (R ⧸ p) := ⟨⊥,Ideal.isPrime_bot⟩
  let Q := P.comap (algebraMap R (R ⧸ p))
  rw [(Algebra.TensorProduct.quotIdealMapEquivQuotTensor S p).toLinearEquiv.finrank_eq]
  calc
    _ = Module.rankAtStalk (TensorProduct R (R ⧸ p) S) P := by
      rw [Module.rankAtStalk_eq_finrank_of_free]; rfl
    _ = Module.rankAtStalk S Q := Module.rankAtStalk_baseChange P
    _ = Module.finrank R S := by rw [Module.rankAtStalk_eq,Ideal.finrank_fiber_eq_finrank]

/-- At a rational point a fiber of the same rank as the extended
constants has a unique specialization that preserves those constants. -/
theorem rational_fiber_specialization [Module.Finite A B] (f : A →ₐ[k] k)
    (p : Ideal A) (hp : p=RingHom.ker f.toRingHom)
    (dimension : Module.finrank (A ⧸ p) (B ⧸ p.map (algebraMap A B))=Module.finrank k T) :
    ∃! g : B →ₐ[k] T,
      (∀ a : A, g (algebraMap A B a)=algebraMap k T (f a)) ∧
      (∀ t : T, g (algebraMap T B t)=t) := by
  classical
  subst p
  let p := RingHom.ker f.toRingHom
  let q := p.map (algebraMap A B)
  let e : (A ⧸ p) ≃ₐ[k] k := Ideal.quotientKerAlgEquivOfSurjective
    (fun a => ⟨algebraMap k A a,f.commutes a⟩)
  have prime : p.IsMaximal := RingHom.ker_isMaximal_of_surjective _
    (fun a => ⟨algebraMap k A a,f.commutes a⟩)
  let := Ideal.Quotient.field p
  have baseRank : Module.finrank k (A ⧸ p)=1 := e.toLinearEquiv.finrank_eq.trans
    (Module.finrank_self k)
  let : IsScalarTower k (A ⧸ p) (B ⧸ q) := IsScalarTower.of_algebraMap_eq (fun x => by
    change Ideal.Quotient.mk q (algebraMap k B x)=Ideal.Quotient.mk q (algebraMap A B (algebraMap k A x))
    rw [IsScalarTower.algebraMap_apply k A B])
  have dimensions : Module.finrank k (B ⧸ q)=Module.finrank k T := by
    rw [← Module.finrank_mul_finrank k (A ⧸ p) (B ⧸ q),baseRank,one_mul]
    exact dimension
  have pos : 0<Module.finrank k (B ⧸ q) := dimensions.symm ▸ Module.finrank_pos
  have finite : Module.Finite k (B ⧸ q) := Module.finite_of_finrank_pos pos
  have nontrivial : Nontrivial (B ⧸ q) := Module.finrank_pos_iff.mp pos
  let h : T →ₐ[k] (B ⧸ q) := (Ideal.Quotient.mkₐ k q).comp (IsScalarTower.toAlgHom k T B)
  let equiv : T ≃ₐ[k] (B ⧸ q) := AlgEquiv.ofBijective h
    ⟨h.injective,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimensions.symm
      (f:=h.toLinearMap)).mp h.injective⟩
  let g : B →ₐ[k] T := equiv.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k q)
  have liftA (a : A) : g (algebraMap A B a)=algebraMap k T (f a) := by
    apply equiv.injective
    rw [equiv.commutes]
    change equiv (equiv.symm _)=_
    rw [equiv.apply_symm_apply]
    rw [← Ideal.Quotient.mk_algebraMap]
    change Ideal.Quotient.mk q (algebraMap A B a)=Ideal.Quotient.mk q (algebraMap k B (f a))
    rw [IsScalarTower.algebraMap_apply k A B,Ideal.Quotient.eq,←map_sub]
    apply Ideal.mem_map_of_mem
    change f (a-algebraMap k A (f a))=0
    simp
  have liftT (t : T) : g (algebraMap T B t)=t := equiv.symm_apply_apply t
  refine ⟨g,⟨liftA,liftT⟩,?_⟩
  intro w hw
  have vanish : q ≤ RingHom.ker w.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change w (algebraMap A B a)=0
    rw [hw.1]
    change f a=0 at ha
    rw [ha,map_zero]
  let u := Ideal.Quotient.liftₐ q w (fun z hz => vanish hz)
  ext z
  obtain ⟨t,ht⟩ := equiv.surjective (Ideal.Quotient.mk q z)
  change u (Ideal.Quotient.mk q z)=equiv.symm (Ideal.Quotient.mk q z)
  rw [←ht,equiv.symm_apply_apply]
  exact hw.2 t

/-- A finite flat constant extension of the expected degree has a
unique lift of every rational point, and the joint automorphism acts on
its residue field as the arithmetic Frobenius. -/
theorem specialize_frobenius [Finite k] [IsDomain A] [Module.Finite A B] [Module.Flat A B]
    (f : A →ₐ[k] k) (σ : B ≃ₐ[A] B) (degree : Module.finrank A B=Module.finrank k T)
    (action : ∀ t : T, σ (algebraMap T B t)=algebraMap T B (t^(Nat.card k))) :
    ∃ g : B →ₐ[k] T, (∀ a : A, g (algebraMap A B a)=algebraMap k T (f a)) ∧
      (∀ t : T, g (algebraMap T B t)=t) ∧ ∀ z : B, g (σ z)=(g z)^(Nat.card k) := by
  classical
  let := Fintype.ofFinite k
  let p := RingHom.ker f.toRingHom
  have : p.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨algebraMap k A a,f.commutes a⟩)
  obtain ⟨g,⟨ga,gt⟩,unique⟩ := rational_fiber_specialization (B:=B) f p rfl ((fiber_rank p).trans degree)
  let τ := FiniteField.frobeniusAlgEquivOfAlgebraic k T
  let w : B →ₐ[k] T := τ.symm.toAlgHom.comp (g.comp (σ.restrictScalars k).toAlgHom)
  have eq : w=g := unique w ⟨by
    intro a
    change τ.symm (g (σ (algebraMap A B a)))=_
    rw [σ.commutes,ga,τ.symm.commutes],by
    intro t
    change τ.symm (g (σ (algebraMap T B t)))=_
    rw [action,gt,Nat.card_eq_fintype_card]
    exact τ.symm_apply_apply t⟩
  refine ⟨g,ga,gt,fun z => ?_⟩
  have h : τ.symm (g (σ z))=g z := DFunLike.congr_fun eq z
  rw [←h,Nat.card_eq_fintype_card]
  exact (τ.apply_symm_apply _).symm

end
end Fpt.Kosters
