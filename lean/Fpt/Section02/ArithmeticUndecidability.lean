import Fpt.Section02.ArithmeticModel
import Fpt.References.MatiyasevichRobinsonDavisPutnam
import Fpt.References.PolynomialInputs
import Fpt.References.SingleEquation
import Hilbert10.Endpoints

/-! The decision-problem reduction of §2.4. The arithmetic interpretation is
used only at a nonconstant parameter. Taking the exponent as the varying
input gives a computable family of ordinary prime-field polynomial inputs. -/
namespace Fpt.Arithmetic
open MvPolynomial PolynomialInputs
noncomputable section
variable {p ℓ Q : ℕ} [hp : Fact p.Prime] {Φ : BinaryFormula} {F : EFormula (Fin 3)}

private def parameterize (q Q : ℕ) (B : BinaryFormula) : BinaryFormula :=
  let v := (X (.inl 0) : Term (Fin 2 ⊕ Fin 1))
  let x := (X (.inl 1) : Term (Fin 2 ⊕ Fin 1))
  let u := (X (.inr 0) : Term (Fin 2 ⊕ Fin 1))
  ((EFormula.neAtom (u^q) u).conj ((EFormula.atom v (u^Q-u)).conj (B.call ![x,u]))).quantify

private theorem parameterize_iff {q Q : ℕ} {K : Type} [Field K] (B : BinaryFormula) (v x : K) :
    (parameterize q Q B).Holds v x ↔ ∃ u : K, u^q ≠ u ∧ v=g Q u ∧ B.Holds x u := by
  unfold parameterize BinaryFormula.Holds
  simp only [EFormula.realize_quantify,Fin.exists_fin_succ_pi,Fin.exists_fin_zero_pi,
    EFormula.realize_conj,EFormula.realize_neAtom,EFormula.realize_atom,realize_pair]
  simp [g,BinaryFormula.Holds]

theorem interpreted_unary_canonical (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q)
    (hQ : 25≤Q) (hF : IsDirectedFrob p F) (θ : PPV.PositiveFormula (Fin 1))
    {k : Type} [Field k] [Finite k] [CharP k p] {u : RatFunc k} (hu : ¬IsConstant u) (n : ℕ) :
    BinaryFormula.Holds (interpreted p ℓ Q Φ F θ) ((g Q u)^n) u ↔ θ.Realize p ![n] := by
  constructor
  · intro h
    obtain ⟨d,P,mark⟩ := exists_marked (p:=p) hu hQp (by omega : 5≤Q)
    obtain ⟨a,ha,hθ⟩ := interpreted_sound hΦ hQp hQ hF θ ![(g Q u)^n,u] hu mark h
    have e : n=a 0 := mark.injective ((map_pow ..).symm.trans (ha 0))
    have he : a = ![n] := by funext i; fin_cases i; exact e.symm
    rwa [he] at hθ
  · intro h
    have e : (Fin.snoc (fun i : Fin 1 => (g Q u)^(![n] i)) u) = ![(g Q u)^n,u] := by
      funext i
      fin_cases i <;> rfl
    unfold BinaryFormula.Holds
    rw [← e]
    exact interpreted_complete hΦ hQp (by omega) hF θ u hu ![n] h

/-- Every recursively enumerable predicate on the naturals reduces to
solvability of a prime-field polynomial over each fixed finite k(t).
The only field-theoretic hypothesis is the existential pole predicate. -/
theorem re_reduces_solvability (hΦ : IsPolePredicate p ℓ Φ) {R : ℕ → Prop} (hR : REPred R)
    (k : Type) [Field k] [Finite k] [CharP k p] : R ≤₀ Solvable (RatFunc k) (p := p) := by
  let := Fintype.ofFinite k
  let q := Fintype.card k
  let Q := p^25
  have hQ : 25≤Q := (Nat.lt_pow_self hp.out.one_lt).le
  have hpow : IsPower p Q := ⟨25,rfl⟩
  obtain ⟨F,hF⟩ := exists_directedFrob hΦ
  obtain ⟨θ,hθ⟩ := DPRM.positive_of_rePred (Hilbert10.REPred.fin_one hR)
  let B : BinaryFormula := interpreted p ℓ Q Φ F θ
  let N : SingleEquation.Norm (Fin 2) := DDF.pairEq q (X (.inl 0)) (X (.inl 1))
  have hN (v : Fin 2 → RatFunc k) : SingleEquation.Anisotropic N v := by
    intro a b
    simpa [N,q,DDF.pairEq] using DDF.pairEq_zero_iff a b
  let e := SingleEquation.compress N (parameterize q Q B)
  obtain ⟨s,hs⟩ := PolynomialInputs.represent e.poly
  refine ⟨PolynomialInputs.specialize p s,(PolynomialInputs.specialize_prim p s).to_comp,?_⟩
  intro n
  rw [specialize_iff p e s hs]
  have he (v : RatFunc k) : e.Holds ![v,v^n] ↔
      ∃ u : RatFunc k, ¬IsConstant u ∧ v=g Q u ∧ B.Holds (v^n) u := by
    rw [SingleEquation.compress_iff _ _ _ (hN _)]
    change (parameterize q Q B).Holds v (v^n) ↔ _
    rw [parameterize_iff]
    simp only [q,ne_eq,DDF.pow_card_eq_iff_constant,IsConstant]
  have hB {u : RatFunc k} (hu : ¬IsConstant u) : B.Holds ((g Q u)^n) u ↔ R n :=
    (interpreted_unary_canonical hΦ hpow hQ hF θ hu n).trans (hθ p hp.out.one_lt _)
  constructor
  · intro h
    have hu : ¬IsConstant (RatFunc.X : RatFunc k) := by
      rintro ⟨a,ha⟩
      exact Polynomial.X_ne_C a (by simpa using congrArg RatFunc.num ha)
    exact ⟨g Q RatFunc.X,(he _).mpr ⟨RatFunc.X,hu,rfl,(hB hu).mpr h⟩⟩
  · rintro ⟨v,hv⟩
    obtain ⟨u,hu,rfl,ht⟩ := (he v).mp hv
    exact (hB hu).mp ht

/-- Proposition 2.19. This is a many-one reduction on actual input codes
for Hilbert's tenth problem and for existential ring sentences. -/
theorem h10_reduces_existential_theory (hΦ : IsPolePredicate p ℓ Φ)
    (k : Type) [Field k] [Finite k] [CharP k p] :
    Hilbert10.NatSolvable ≤₀ PolynomialInputs.Truth (RatFunc k) (p := p) := by
  let : Inhabited Hilbert10.PolynomialCode := ⟨⟨[]⟩⟩
  have hRE : REPred fun n : ℕ => Hilbert10.NatSolvable
      ((Encodable.decode (α := Hilbert10.PolynomialCode) n).getD default) :=
    Partrec.comp Hilbert10.rePred_natSolvable
      (Computable.option_getD Computable.decode (Computable.const default))
  exact manyOneReducible_toNat.trans ((re_reduces_solvability hΦ hRE k).trans (reduces_truth _ _))

end
end Fpt.Arithmetic
