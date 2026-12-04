import Fpt.Section02.PackingConstruction
import Fpt.Section02.PowerModel

/-! Canonical field representatives of the two polynomial congruences. -/
namespace Fpt.Encoding
open Polynomial Arithmetic
noncomputable section
variable {p ℓ Q : ℕ} [hp : Fact p.Prime] {Φ : BinaryFormula} {F : EFormula (Fin 3)}
variable {k : Type} [Field k] [Finite k] [CharP k p]

def packedTest (p ℓ Q : ℕ) [Fact p.Prime] (Φ : BinaryFormula) (F : EFormula (Fin 3)) :=
  packedFormula Q ℓ (interpreted p ℓ Q Φ F (packingFormula p Q)) (heightTest p ℓ Q Φ F)
    (Power.powerTest p ℓ Q Φ F) Φ

theorem packedTest_constant (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 25≤Q)
    (hF : IsDirectedFrob p F) {c x u : RatFunc k} (hu : IsConstant u)
    (h : (packedTest p ℓ Q Φ F).Realize ![c,x,u]) : IsConstant x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hx,_⟩ := (packedFormula_iff ..).mp h
  exact heightTest_constant hΦ hQp hQ hF hu hx

theorem packedTest_complete (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 25≤Q)
    (hF : IsDirectedFrob p F) {u : RatFunc k} (hu : ¬IsConstant u) (f : Polynomial (ZMod p)) :
    (packedTest p ℓ Q Φ F).Realize ![(g Q u)^(code f),primeEval p f ((g Q u)^(Pasten.lambda p)),u] := by
  let γ := g Q u
  let L := Pasten.lambda p
  let x := primeEval p f (γ^L)
  have hγ : InPrimePolyRing p γ u := g_primePolynomial u
  have hx : InPrimePolyRing p x u := primeEval_primePolynomial (primePolynomial_pow hγ L) f
  obtain ⟨Cx,hCx⟩ := heightBound_of_primePolyRing hΦ (by omega : 1<Q) hu hx
  obtain ⟨β,fStar,hchoice⟩ := packing_choices (by omega : 5≤Q) f Cx
  let W := primeEval p fStar γ
  obtain ⟨Cw,hCw⟩ := heightBound_of_primePolyRing hΦ (by omega : 1<Q) hu
    (show InPrimePolyRing p W u from primeEval_primePolynomial hγ fStar)
  obtain ⟨N,M,hrel⟩ := hchoice Cw
  let v : Fin 7 → ℕ := ![code f,code fStar,N,M,β,Cx,Cw]
  have hR := interpreted_complete hΦ hQp (by omega) hF (packingFormula p Q) u hu v
    ((packingFormula_iff _).mpr hrel)
  have hR' : (interpreted p ℓ Q Φ F (packingFormula p Q)).Realize
      ![γ^(code f),γ^(code fStar),γ^N,γ^M,γ^β,γ^Cx,γ^Cw,u] := by
    convert hR using 1
    funext i
    fin_cases i <;> rfl
  have hrel' : (¬p ∣ M) ∧ 0<M ∧ 0<β ∧
    (X^M-1 ∣ (1+X)^N-fStar) ∧ (X^(2*β) ∣ fStar-(1+X^β*f.comp (X^L))) ∧
    Cx+Q*L*f.natDegree < β*(Q-4) ∧ Cw+Q*fStar.natDegree < Q*(M-4) := by
    simpa [PackingRelation,L] using hrel
  obtain ⟨_,hM,_,hdiv₁,hdiv₂,_⟩ := hrel'
  have hminus : X^M-1 ∣ fStar-(1+X)^N := by simpa only [neg_sub] using dvd_neg.mpr hdiv₁
  obtain ⟨t₁,ht₁⟩ := hminus.trans (dvd_pow_self _ hΦ.prime.ne_zero)
  obtain ⟨t₂,ht₂⟩ := hdiv₂
  let E := eval₂RingHom (ZMod.castHom (dvd_refl p) (RatFunc k)) γ
  have hstar : E fStar=W := rfl
  have hfc : E (f.comp (X^L))=x := by simp [E,x,primeEval,eval₂_comp]
  have he₁ : (γ^M-1)*E t₁=(W-(1+γ)^N)^ℓ := by
    simpa only [map_pow,map_sub,map_add,map_mul,hstar,map_one,show E X=γ by simp [E]]
      using (congrArg E ht₁).symm
  have he₂ : (γ^β)^2*E t₂=W-1-γ^β*x := by
    have hh := congrArg E ht₂
    simp only [map_pow,map_sub,map_add,map_mul,hstar,hfc,map_one,show E X=γ by simp [E]] at hh
    rw [← pow_mul,Nat.mul_comm β 2]
    linear_combination -hh
  obtain ⟨d,P,mark⟩ := exists_marked (p := p) hu hQp (by omega)
  have hV : γ^M≠1 := by
    intro he
    have hv : P.val γ^M=P.val γ^0 := by rw [← map_pow,he,map_one,pow_zero]
    exact hM.ne' (mark.injective hv)
  have hY : γ^β≠0 := pow_ne_zero _ (g_ne_zero_of_nonconstant hu (by omega))
  apply (packedFormula_iff ..).mpr
  exact ⟨γ^(code fStar),γ^N,γ^M,γ^β,γ^Cx,γ^Cw,(1+γ)^N,γ^M,W,γ^β,E t₁,E t₂,hR',
    heightTest_complete hΦ hQp hQ hF (hCx Cx le_rfl),heightTest_complete hΦ hQp hQ hF (hCw Cw le_rfl),
    Power.powerTest_complete hΦ hQp hQ hF hu (primePolynomial_one_add hγ) N,
    Power.powerTest_complete hΦ hQp hQ hF hu hγ M,Power.powerTest_complete hΦ hQp hQ hF hu hγ β,
    hV,he₁,hΦ.complete k _ u hu (primeEval_primePolynomial hγ t₁),hY,he₂,
    hΦ.complete k _ u hu (primePolynomial_mul hγ (primePolynomial_pow (primeEval_primePolynomial hγ t₂) ℓ))⟩

end
end Fpt.Encoding
