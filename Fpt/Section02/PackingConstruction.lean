import Fpt.Section02.PackingRelations
import Fpt.References.MatiyasevichRobinsonDavisPutnam
import Fpt.Section02.ArithmeticModel

/-! Numerical definitions and field witnesses used by the coefficient
predicate. The quantifiers are independent of the constant field. -/
namespace Fpt.Encoding
open Polynomial Arithmetic
noncomputable section
variable {p ℓ Q : ℕ} [hp : Fact p.Prime] {Φ : BinaryFormula} {F : EFormula (Fin 3)}
variable {k : Type} [Field k] [Finite k] [CharP k p]

private theorem packing_definable (p Q : ℕ) [Fact p.Prime] :
    ∃ θ : PPV.PositiveFormula (Fin 7), ∀ v, θ.Realize p v ↔ PackingRelation p Q v := by
  let : Primcodable (ZMod p) := Primcodable.ofEquiv _ (Fintype.equivFin (ZMod p))
  obtain ⟨θ,hθ⟩ := DPRM.positive_of_rePred (packing_re (p := p) Q)
  exact ⟨θ,hθ p (Fact.out : p.Prime).one_lt⟩

def packingFormula (p Q : ℕ) [Fact p.Prime] := Classical.choose (packing_definable p Q)

theorem packingFormula_iff (v : Fin 7 → ℕ) :
    (packingFormula p Q).Realize p v ↔ PackingRelation p Q v :=
  Classical.choose_spec (packing_definable p Q) v

private theorem decomposition_definable (p Q : ℕ) [Fact p.Prime] :
    ∃ θ : PPV.PositiveFormula (Fin (Q*Pasten.lambda p+1)), ∀ v,
      θ.Realize p v ↔ DecompositionRelation p Q v := by
  let : Primcodable (ZMod p) := Primcodable.ofEquiv _ (Fintype.equivFin (ZMod p))
  obtain ⟨θ,hθ⟩ := DPRM.positive_of_rePred ((decomposition_prim (p := p) Q).computablePred.to_re)
  exact ⟨θ,hθ p (Fact.out : p.Prime).one_lt⟩

def Δ_formula (p Q : ℕ) [Fact p.Prime] := Classical.choose (decomposition_definable p Q)

theorem Δ_formula_iff (v : Fin (Q*Pasten.lambda p+1) → ℕ) :
    (Δ_formula p Q).Realize p v ↔ DecompositionRelation p Q v :=
  Classical.choose_spec (decomposition_definable p Q) v

theorem packedFormula_iff {K : Type*} [Field K] (Q ℓ : ℕ) (R : EFormula (Fin 8))
    (Bound : EFormula (Fin 3)) (Pow : EFormula (Fin 4)) (Φ : BinaryFormula) (c x u : K) :
    (packedFormula Q ℓ R Bound Pow Φ).Realize ![c,x,u] ↔
      ∃ cStar zN zM zβ zCx zCw U V W Y x₁ x₂ : K,
      R.Realize ![c,cStar,zN,zM,zβ,zCx,zCw,u] ∧ Bound.Realize ![x,u,zCx] ∧
      Bound.Realize ![W,u,zCw] ∧ Pow.Realize ![1+g Q u,U,zN,u] ∧
      Pow.Realize ![g Q u,V,zM,u] ∧ Pow.Realize ![g Q u,Y,zβ,u] ∧ V≠1 ∧
      (V-1)*x₁=(W-U)^ℓ ∧ Φ.Holds x₁ u ∧ Y≠0 ∧ Y^2*x₂=W-1-Y*x ∧
      Φ.Holds (g Q u*x₂^ℓ) u := by
  unfold packedFormula
  rw [EFormula.realize_quantify]
  simp only [Fin.exists_fin_succ_pi,Fin.exists_fin_zero_pi,Arithmetic.allFin,
    Matrix.cons_val_zero,Matrix.cons_val_succ,EFormula.realize_conj,EFormula.realize_atom,
    EFormula.realize_neAtom,EFormula.realize_call,Arithmetic.eval_vecCons,Arithmetic.eval_vecEmpty,
    BinaryFormula.Holds]
  simp [g]

omit [Finite k] in
theorem primeEval_comp (f h : Polynomial (ZMod p)) (t : RatFunc k) :
    primeEval p (f.comp h) t = primeEval p f (primeEval p h t) := by
  simp [primeEval,Polynomial.eval₂_comp]

omit [Finite k] in
theorem primeEval_primePolynomial {t u : RatFunc k} (ht : InPrimePolyRing p t u)
    (f : Polynomial (ZMod p)) : InPrimePolyRing p (primeEval p f t) u := by
  obtain ⟨h,hh⟩ := ht
  exact ⟨f.comp h,(primeEval_comp ..).trans (by rw [show primeEval p h u=t from hh])⟩

omit [Finite k] in
theorem g_primePolynomial (u : RatFunc k) : InPrimePolyRing p (g Q u) u :=
  ⟨X^Q-X,by simp [g]⟩

omit [Finite k] in
theorem primePolynomial_pow {t u : RatFunc k} (ht : InPrimePolyRing p t u) (n : ℕ) :
    InPrimePolyRing p (t^n) u := by
  obtain ⟨f,rfl⟩ := ht
  exact ⟨f^n,eval₂_pow ..⟩

omit [Finite k] in
theorem primePolynomial_one_add {t u : RatFunc k} (ht : InPrimePolyRing p t u) :
    InPrimePolyRing p (1+t) u := by
  obtain ⟨f,rfl⟩ := ht
  exact ⟨1+f,by simp⟩

omit [Finite k] in
theorem primePolynomial_mul {t s u : RatFunc k} (ht : InPrimePolyRing p t u)
    (hs : InPrimePolyRing p s u) : InPrimePolyRing p (t*s) u := by
  obtain ⟨f,rfl⟩ := ht
  obtain ⟨h,rfl⟩ := hs
  exact ⟨f*h,eval₂_mul ..⟩

/-- The first size constraint is imposed before choosing the auxiliary
polynomial, and the period is chosen after fixing its height certificate. -/
theorem packing_choices (hQ : 5≤Q) (f : Polynomial (ZMod p)) (Cx : ℕ) :
    ∃ (β : ℕ) (fStar : Polynomial (ZMod p)), ∀ Cw : ℕ, ∃ N M : ℕ,
      PackingRelation p Q ![code f,code fStar,N,M,β,Cx,Cw] := by
  let L := Pasten.lambda p
  have hL : 0<L := pow_pos (Pasten.rho_prime p).pos _
  let a := Cx+Q*L*f.natDegree
  let β := 1+L*(a+1)
  have hmod : β ≡ 1 [MOD L] := by simp [β,Nat.ModEq]
  have hβ : 0<β := by simp [β]
  have hlt : a<β*(Q-4) := by
    have hstep := Nat.le_mul_of_pos_left (a+1) hL
    exact (show a<β by omega).trans_le (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨fStar,hdiv,hM⟩ := Pasten.packed_congruences f hmod
  refine ⟨β,fStar,fun Cw => ?_⟩
  let r := Pasten.rho p
  let m := Pasten.nu p+Cw+Q*fStar.natDegree+5
  have hr : 1<r := (Pasten.rho_prime p).one_lt
  have hbig := Nat.lt_pow_self (n := m) hr
  have hM' : Cw+Q*fStar.natDegree< Q*(r^m-4) := by
    exact (show Cw+Q*fStar.natDegree < r^m-4 by omega).trans_le (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨N,hN⟩ := hM m (by omega)
  refine ⟨N,r^m,?_⟩
  have hcop := (hp.out.coprime_iff_not_dvd).mp ((Pasten.rho_coprime hp.out).symm.pow_right m)
  simpa [PackingRelation,decode_code] using
    (show (¬p ∣ r^m) ∧ 0<r^m ∧ 0<β ∧
      (X^(r^m)-1 ∣ (1+X)^N-fStar) ∧ (X^(2*β) ∣ fStar-(1+X^β*f.comp (X^L))) ∧
      a < β*(Q-4) ∧ Cw+Q*fStar.natDegree < Q*(r^m-4) from
      ⟨hcop,pow_pos (Pasten.rho_prime p).pos m,hβ,hN,hdiv,hlt,hM'⟩)

end
end Fpt.Encoding
