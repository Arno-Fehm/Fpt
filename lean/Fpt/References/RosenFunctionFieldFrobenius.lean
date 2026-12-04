import Fpt.References.RosenCoverFibers
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict

/-! The prime-count criterion on the actual integral closure of
`k[T]` in a finite Galois function field. Its automorphism is the
restriction of the prescribed field automorphism, and the output is a
maximal ideal stable under that automorphism with the required
arithmetic residue Frobenius. -/
namespace Fpt.Rosen
noncomputable section
open Polynomial
variable (k L : Type*) [Field k] [Finite k] [Field L]
  [Algebra (RatFunc k) L] [Algebra (Polynomial k) L]
  [IsScalarTower (Polynomial k) (RatFunc k) L] [FunctionField k L] [IsGalois (RatFunc k) L]

abbrev IntegralModel := FunctionField.ringOfIntegers k L

private noncomputable local instance constants : Algebra k (IntegralModel k L) :=
  ((algebraMap (Polynomial k) (IntegralModel k L)).comp C).toAlgebra

private local instance constantTower : IsScalarTower k (Polynomial k) (IntegralModel k L) :=
  IsScalarTower.of_algebraMap_eq' rfl

def integralAction (σ : L ≃ₐ[RatFunc k] L) : IntegralModel k L ≃ₐ[Polynomial k] IntegralModel k L :=
  galRestrict (Polynomial k) (RatFunc k) L (IntegralModel k L) σ

/-- A bound on the number of points above one affine-line coordinate;
it depends only on the extension. -/
def coverDegree : ℕ := (CoverGenerators.ofFinite (k:=k) (B:=IntegralModel k L)).degreeBound

abbrev IntegralTwistedPoint (E Ω : Type*) [Field E] [Field Ω] [Algebra k E]
    [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω] (σ : L ≃ₐ[RatFunc k] L) :=
  TwistedPoint k E Ω (IntegralModel k L) (integralAction k L σ)

/-- Rosen's prime selection reduces to a lower bound on the explicit
twisted geometric fixed locus on the integral model. The chosen prime
has full degree and the prescribed automorphism acts by residue Frobenius. -/
theorem prime_of_twist_points {E Ω : Type*} [Field E] [Field Ω] [Finite E]
    [Algebra k E] [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω]
    (σ : L ≃ₐ[RatFunc k] L) (bad : Polynomial k) (hb : bad≠0)
    (many : (((Module.finrank k E/2+1)*(Nat.card k)^(Module.finrank k E/2))+bad.natDegree)
      *coverDegree k L < Nat.card (IntegralTwistedPoint k L E Ω σ)) :
    ∃ (P : Polynomial k) (M : Ideal (IntegralModel k L)), P.Monic ∧ Irreducible P ∧
      P.natDegree=Module.finrank k E ∧ ¬P∣bad ∧ M.IsMaximal ∧
      M.comap (algebraMap (Polynomial k) (IntegralModel k L))=Ideal.span {P} ∧
      M.comap (integralAction k L σ).toRingHom=M ∧ ∀ z : IntegralModel k L,
        Ideal.Quotient.mk M (integralAction k L σ z)=(Ideal.Quotient.mk M z)^(Nat.card k^P.natDegree) := by
  classical
  let A := Polynomial k
  let O := IntegralModel k L
  let j := algebraMap A O
  let e := integralAction k L σ
  obtain ⟨P,M,hm,hi,hd,hbad,hprime,hM,hf⟩ := (CoverGenerators.ofFinite (k:=k) (B:=O)).prime_of_count
    (E:=E) (Ω:=Ω) (σ:=e) bad hb many
  have pn : j P≠0 := fun h => hm.ne_zero ((FunctionField.ringOfIntegers.algebraMap_injective k L)
    (h.trans j.map_zero.symm))
  have pm : j P∈M := by
    change P ∈ M.comap j
    rw [hM]
    exact Ideal.subset_span (Set.mem_singleton P)
  have nonzero : M≠⊥ := fun h => pn (by simpa only [h,Submodule.mem_bot] using pm)
  let := hprime
  have red (z : O) : Ideal.Quotient.mk M (e z)=(Ideal.Quotient.mk M z)^(Nat.card k^P.natDegree) := by
    rw [← map_pow,←sub_eq_zero,←map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hf z)
  have stable : M.comap e.toRingHom=M := by
    ext z
    change e z∈M ↔ z∈M
    rw [←Ideal.Quotient.eq_zero_iff_mem,red,←Ideal.Quotient.eq_zero_iff_mem,
      pow_eq_zero_iff (pow_pos Nat.card_pos _).ne']
  exact ⟨P,M,hm,hi,hd,hbad,hprime.isMaximal nonzero,hM,stable,red⟩

end
end Fpt.Rosen
