import TauCeti.RingTheory.Etale.Galois
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.GaloisClosure

/-! Over a finite field, finite étale morphisms are determined by maps on
geometric points that commute with arithmetic Frobenius. Tau Ceti proves
the corresponding statement for the full absolute Galois action. We pass
from one Frobenius to every automorphism by restricting to a single finite
subextension containing the relevant coordinates. -/

namespace Fpt.MilneConstant.FiniteEtale
noncomputable section
variable {k Ω : Type*} [Field k] [Fintype k] [Field Ω] [Algebra k Ω]
  [IsGalois k Ω] [Algebra.IsAlgebraic k Ω]
local notation "φ" => FiniteField.frobeniusAlgEquivOfAlgebraic k Ω

/-- Every global automorphism agrees with a power of Frobenius on any
prescribed finite set in a Galois algebraic extension of a finite field. -/
theorem agrees_on_finite (σ : Gal(Ω/k)) (s : Set Ω) (hs : s.Finite) :
    ∃ n : ℕ, ∀ x ∈ s, σ x = (φ^n) x := by
  have : Finite s := hs.fintype.finite
  let L := FiniteGaloisIntermediateField.adjoin k s
  have : Finite L := Module.finite_of_finite k
  obtain ⟨i,hi⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k L).surjective
    (AlgEquiv.restrictNormalHom L σ)
  refine ⟨i,fun x hx => ?_⟩
  let y : L := ⟨x,FiniteGaloisIntermediateField.subset_adjoin k s hx⟩
  have e := congrArg (fun g : Gal(L/k) => ((g y : L) : Ω)) hi
  simp only [AlgEquiv.restrictNormalHom_apply,AlgEquiv.coe_pow,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] at e ⊢
  simpa [y] using e.symm

variable {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Finite B]

/-- On points of finite algebras, a Frobenius-equivariant map is equivariant
for every element of the absolute Galois group. -/
theorem equivariant_of_frobenius (u : (B →ₐ[k] Ω) → (A →ₐ[k] Ω))
    (commute : ∀ ψ, u (φ • ψ) = φ • u ψ) (σ : Gal(Ω/k)) (ψ : B →ₐ[k] Ω) :
    u (σ • ψ) = σ • u ψ := by
  have powers (n : ℕ) (ψ : B →ₐ[k] Ω) : u ((φ^n) • ψ) = (φ^n) • u ψ := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_smul,mul_smul,commute,ih]
  ext a
  obtain ⟨n,hn⟩ := agrees_on_finite σ (Set.range ψ ∪ {u ψ a})
    ((Set.finite_range ψ).union (Set.finite_singleton _))
  have hψ : σ • ψ = (φ^n) • ψ := AlgHom.ext (fun b => hn (ψ b) (Or.inl ⟨b,rfl⟩))
  rw [hψ,powers]
  exact (hn (u ψ a) (Or.inr rfl)).symm

/-- Full faithfulness of the finite-field point functor, phrased using the
single arithmetic Frobenius. The underlying map of a morphism is
precomposition of algebra homomorphisms. -/
def algHomEquiv [IsSepClosed Ω] [Algebra.Etale k B] :
    (A →ₐ[k] B) ≃ {u : (B →ₐ[k] Ω) → (A →ₐ[k] Ω) // ∀ ψ, u (φ • ψ) = φ • u ψ} :=
  (Algebra.Etale.algHomEquivMulActionHom Ω).trans
    { toFun := fun f => ⟨f,fun ψ => f.map_smul' φ ψ⟩
      invFun := fun f => ⟨f.1,equivariant_of_frobenius f.1 f.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem algHomEquiv_apply [IsSepClosed Ω] [Algebra.Etale k B] (f : A →ₐ[k] B) (ψ : B →ₐ[k] Ω) :
    (algHomEquiv (Ω := Ω) f).1 ψ = ψ.comp f := rfl

end
end Fpt.MilneConstant.FiniteEtale
