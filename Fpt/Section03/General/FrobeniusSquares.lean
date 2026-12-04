import Fpt.References.RosenChebotarevCore
import Fpt.References.KostersTwist
import Fpt.Section03.General.AuxiliarySquares

/-! A prime with the specified arithmetic Frobenius splits each fixed
quadratic radical. This gives the parity of its degree, the square
condition at infinity, and all the old local square conditions by
polynomial quadratic reciprocity. -/
namespace Fpt.Rosen
noncomputable section
open Polynomial Fpt.CompletedPlace Fpt.CharThree

variable {k L : Type*} [Field k] [Finite k] [Field L] [Algebra (RatFunc k) L]
  [Algebra (Polynomial k) L] [IsScalarTower (Polynomial k) (RatFunc k) L]
  [FunctionField k L] [IsGalois (RatFunc k) L] {σ : L ≃ₐ[RatFunc k] L}

/-- If Frobenius fixes an actual square root of a polynomial in the
finite extension, the polynomial is a square modulo the base prime. -/
theorem FrobeniusPrime.square_of_fixed (v : FrobeniusPrime k L σ) (f : Polynomial k)
    {y : L} (square : y^2=algebraMap (Polynomial k) L f) (fixed : σ y=y) :
    IsSquare (AdjoinRoot.mk v.polynomial f) := by
  classical
  let P := v.polynomial
  let Q := AdjoinRoot P
  let O := IntegralModel k L
  let M := v.ideal
  let := Fact.mk v.irreducible
  have : M.IsMaximal := v.maximal
  let := Ideal.Quotient.field M
  let j : Q →+* (O ⧸ M) := Ideal.Quotient.lift (Ideal.span {P})
    ((Ideal.Quotient.mk M).comp (algebraMap (Polynomial k) O)) (by
      intro w hw
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      change w∈M.comap (algebraMap (Polynomial k) O)
      rw [v.contraction]
      exact hw)
  let : Algebra Q (O ⧸ M) := j.toAlgebra
  have it : IsIntegral (Polynomial k) y :=
    ⟨X^2-C f,monic_X_pow_sub_C _ (by decide),by simp [square]⟩
  let z : O := ⟨y,it⟩
  have fz : integralAction k L σ z=z := by
    apply Subtype.ext
    exact (algebraMap_galRestrict_apply (Polynomial k) σ z).trans fixed
  have fzz : z*z=algebraMap (Polynomial k) O f := by
    apply Subtype.ext
    change y*y=algebraMap (Polynomial k) L f
    simpa only [pow_two] using square
  let := Fintype.ofFinite k
  have : Module.Finite k Q := (AdjoinRoot.powerBasis v.monic.ne_zero).finite
  have : Finite Q := Module.finite_of_finite k
  let := Fintype.ofFinite Q
  have card : Nat.card Q=(Nat.card k)^P.natDegree := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=k) (V:=Q)]
    rw [show Module.finrank k Q=P.natDegree from finrank_quotient_span_eq_natDegree]
  have h : (Ideal.Quotient.mk M z)^(Nat.card Q)=Ideal.Quotient.mk M z := by
    rw [card,← v.residue z,fz]
  obtain ⟨t,ht⟩ := (Fpt.Kosters.fixed_by_frobenius (k:=Q) _).mp h
  refine ⟨t,j.injective ?_⟩
  change Ideal.Quotient.mk M (algebraMap (Polynomial k) O f)=j (t*t)
  rw [map_mul,show j t=Ideal.Quotient.mk M z from ht,←map_mul,fzz]

variable {k : Type} [Field k] [Finite k] [CharP k 3]
variable {L : Type*} [Field L] [Algebra (RatFunc k) L] [Algebra (Polynomial k) L]
  [IsScalarTower (Polynomial k) (RatFunc k) L] [FunctionField k L] [IsGalois (RatFunc k) L]
  {σ : L ≃ₐ[RatFunc k] L}

/-- The even degree and completed local square conditions on the very
same prime that realizes the prescribed Frobenius on both root fields. -/
theorem FrobeniusPrime.auxiliary_squares (v : FrobeniusPrime k L σ)
    {ι : Type*} (b : ι → Polynomial k) (monic : ∀ i, (b i).Monic) (irr : ∀ i, Irreducible (b i))
    (different : ∀ i, ¬v.polynomial∣b i) {a : k} (nonsquare : ¬IsSquare a)
    (fixedConst : ∃ y : L, y^2=algebraMap (Polynomial k) L (C a) ∧ σ y=y)
    (fixedBad : ∀ i, ∃ y : L, y^2=algebraMap (Polynomial k) L (b i) ∧ σ y=y) :
    Even v.polynomial.natDegree ∧ IsSquare (polynomialMap (none : Place k) v.polynomial) ∧
      ∀ i, IsSquare (polynomialMap (some (primePlace (irr i)) : Place k) v.polynomial) := by
  classical
  let := Fact.mk v.irreducible
  obtain ⟨y,ys,yf⟩ := fixedConst
  have even := even_degree_of_constant_square nonsquare v.monic (v.square_of_fixed _ ys yf)
  refine ⟨even,monic_even_square_at_infinity v.monic v.irreducible even,fun i => ?_⟩
  let := Fintype.ofFinite k
  let := Fact.mk (irr i)
  have hc : ringChar k≠2 := by rw [ringChar.eq k 3]; decide
  obtain ⟨w,ws,wf⟩ := fixedBad i
  have sq := (polynomial_quadratic_reciprocity hc v.monic (monic i)
    (even.mul_right (b i).natDegree)).mp (v.square_of_fixed _ ws wf)
  apply local_square_of_residue (irr i) _ sq
  exact fun d => different i (((irr i).associated_of_dvd v.irreducible d).symm.dvd)

end
end Fpt.Rosen
