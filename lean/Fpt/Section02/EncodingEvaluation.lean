import Fpt.Section02.PackingModel
import Fpt.Section02.Decomposition
import Fpt.Section02.FrobeniusSubfield
import Fpt.Section02.MarkedPlaces

/-! Section 2.6, Proposition 2.27. Evaluating the polynomial decomposition
at the same parameter recombines the values obtained from the packed tests. -/
namespace Fpt.Encoding
open Polynomial
noncomputable section

private theorem realize_decomposition_call {D : ℕ} {α K : Type} [CommRing K]
    (Δ : EFormula (Fin (D+1+1))) (c : Term α) (cs : Fin D → Term α) (u : Term α) (v : α → K) :
    (Δ.call (Fin.snoc (Fin.cons c cs) u)).Realize v ↔ Δ.Realize
      (Fin.snoc (Fin.cons (MvPolynomial.eval₂Hom (Int.castRingHom K) v c)
        (fun j => MvPolynomial.eval₂Hom (Int.castRingHom K) v (cs j)))
        (MvPolynomial.eval₂Hom (Int.castRingHom K) v u)) := by
  rw [EFormula.realize_call]
  apply iff_of_eq
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp
  · simp only [Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem evalFormula_iff {K : Type} [CommRing K] (D : ℕ) (Δ : EFormula (Fin (D+1+1)))
    (packed : EFormula (Fin 3)) (c x u : K) :
    (evalFormula D Δ packed).Realize ![c,x,u] ↔ ∃ cs xs : Fin D → K,
      Δ.Realize (Fin.snoc (Fin.cons c cs) u) ∧ x = ∑ j : Fin D, u^(j:ℕ)*xs j ∧
      ∀ j, packed.Realize ![cs j,xs j,u] := by
  unfold evalFormula
  rw [EFormula.realize_quantify]
  have h₂ : ![c,x,u] (2 : Fin 3) = u := rfl
  simp only [EFormula.realize_conj,EFormula.realize_atom,Arithmetic.realize_allFin,
    realize_decomposition_call,realize_triple]
  simp only [MvPolynomial.eval₂Hom_X',Sum.elim_inl,Sum.elim_inr,
    Matrix.cons_val_zero,Matrix.cons_val_one,map_sum,map_mul,map_pow,h₂]
  constructor
  · rintro ⟨w,⟨hr,hx⟩,hw⟩
    exact ⟨_,_,hr,hx,hw⟩
  · rintro ⟨cs,xs,hr,hx,hw⟩
    refine ⟨Fin.append cs xs,⟨?_,?_⟩,?_⟩
    · simpa only [Fin.append_left,Fin.append_right] using hr
    · simpa only [Fin.append_left,Fin.append_right] using hx
    · simpa only [Fin.append_left,Fin.append_right] using hw

variable {p ℓ Q : ℕ} [hp : Fact p.Prime] {Φ : BinaryFormula} {F packed : EFormula (Fin 3)}
variable {θ : PPV.PositiveFormula (Fin (Q*Pasten.lambda p+1))}
variable {k : Type} [Field k] [Finite k] [CharP k p]

/-- The canonical parameter has the degree used to index the witnesses in Eval. -/
theorem basisParameter_monic_degree (hQ : 1<Q) :
    (basisParameter p Q).Monic ∧ (basisParameter p Q).natDegree = Q*Pasten.lambda p := by
  have hd : (X : Polynomial (ZMod p)).degree < Q := by
    rw [degree_X]; exact_mod_cast hQ
  have hn : (X : Polynomial (ZMod p)).natDegree < (X^Q : Polynomial (ZMod p)).natDegree := by simpa using hQ
  exact ⟨(monic_X_pow_sub hd).pow _,by simp [basisParameter,natDegree_pow,
    natDegree_sub_eq_left_of_natDegree_lt hn,Nat.mul_comm]⟩

omit hp in
private theorem basisParameter_pos (hQ : 1<Q) : 0<Q*Pasten.lambda p := by
  apply Nat.mul_pos (by omega)
  unfold Pasten.lambda Pasten.rho
  split <;> positivity

private theorem decomposition (hQ : 1<Q) (f : Polynomial (ZMod p)) :
    ∃ fs : Fin (Q*Pasten.lambda p) → Polynomial (ZMod p),
      f = ∑ j : Fin (Q*Pasten.lambda p), X^(j:ℕ)*(fs j).comp (basisParameter p Q) := by
  obtain ⟨hm,hd⟩ := basisParameter_monic_degree (p := p) hQ
  rw [← hd]
  exact exists_decomposition (basisParameter p Q) hm (hd ▸ basisParameter_pos hQ) f

private theorem eval_decomposition {K : Type} [Field K] [CharP K p]
    (u : K) (f : Polynomial (ZMod p)) (fs : Fin (Q*Pasten.lambda p) → Polynomial (ZMod p))
    (hf : f = ∑ j : Fin (Q*Pasten.lambda p), X^(j:ℕ)*(fs j).comp (basisParameter p Q)) :
    primeEval p f u = ∑ j : Fin (Q*Pasten.lambda p), u^(j:ℕ)*primeEval p (fs j) ((g Q u)^(Pasten.lambda p)) := by
  rw [hf]
  simp [primeEval,eval₂_finsetSum,eval₂_mul,eval₂_pow,eval₂_comp,basisParameter,g]

/-- The polynomial read from the input code has the claimed value at u,
at every marked place simultaneously. -/
theorem recombine_sound (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q)
    (hQ : 25≤Q) (hF : IsDirectedFrob p F) (hθ : ∀ a, θ.Realize p a ↔ DecompositionRelation p Q a)
    {u c x : RatFunc k} (hu : ¬IsConstant u) {d : ℕ} {P : Place k} (mark : Arithmetic.Marked p Q u d P)
    (hpacked : ∀ {s y : RatFunc k}, packed.Realize ![s,y,u] → ∃ f : Polynomial (ZMod p),
      P.val s=P.val (g Q u)^(code f) ∧ y=primeEval p f ((g Q u)^Pasten.lambda p))
    (h : (evalFormula (Q*Pasten.lambda p) (Arithmetic.interpreted p ℓ Q Φ F θ) packed).Realize ![c,x,u]) :
    ∃ f : Polynomial (ZMod p), P.val c=P.val (g Q u)^(code f) ∧ x=primeEval p f u := by
  let D := Q*Pasten.lambda p
  obtain ⟨cs,xs,hr,hx,hw⟩ := (evalFormula_iff ..).mp h
  let v : Fin (D+1+1) → RatFunc k := Fin.snoc (Fin.cons c cs) u
  have hu' : ¬IsConstant (v (Fin.last (D+1))) := by simpa [v,D] using hu
  have hm : Arithmetic.Marked p Q (v (Fin.last (D+1))) d P := by simpa [v,D] using mark
  obtain ⟨a,ha,hrel⟩ := Arithmetic.interpreted_sound hΦ hQp hQ hF θ v hu' hm hr
  have hargs (i : Fin (D+1)) : P.val ((Fin.cons c cs : Fin (D+1) → RatFunc k) i) =
      P.val (g Q u)^(a i) := by
    simpa only [v,D,Fin.snoc_castSucc,Fin.snoc_last] using ha i
  have hd := (hθ a).mp hrel
  refine ⟨decode p (a 0),by simpa only [code_decode,Fin.cons_zero] using hargs 0,?_⟩
  rw [hx,eval_decomposition u _ _ hd]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨f,hval,hf⟩ := hpacked (hw j)
  have hj : P.val (cs j) = P.val (g Q u)^(a j.succ) := by simpa only [Fin.cons_succ] using hargs j.succ
  have hc := mark.injective (hval.symm.trans hj)
  rw [← hc,decode_code,hf]

/-- The decomposition of f gives canonical witnesses for all the packed tests. -/
theorem recombine_complete (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q)
    (hQ : 25≤Q) (hF : IsDirectedFrob p F) (hθ : ∀ a, θ.Realize p a ↔ DecompositionRelation p Q a)
    {u : RatFunc k} (hu : ¬IsConstant u)
    (hpacked : ∀ f : Polynomial (ZMod p),
      packed.Realize ![(g Q u)^(code f),primeEval p f ((g Q u)^Pasten.lambda p),u])
    (f : Polynomial (ZMod p)) :
    (evalFormula (Q*Pasten.lambda p) (Arithmetic.interpreted p ℓ Q Φ F θ) packed).Realize
        ![(g Q u)^(code f),primeEval p f u,u] := by
  obtain ⟨fs,hfs⟩ := decomposition (by omega : 1<Q) f
  let a : Fin (Q*Pasten.lambda p+1) → ℕ := Fin.cons (code f) (fun j => code (fs j))
  have hrel : θ.Realize p a := (hθ _).mpr (by simpa [a,DecompositionRelation] using hfs)
  have hr := Arithmetic.interpreted_complete hΦ hQp (by omega) hF θ u hu a hrel
  apply (evalFormula_iff ..).mpr
  refine ⟨fun j => (g Q u)^(code (fs j)),fun j => primeEval p (fs j) ((g Q u)^Pasten.lambda p),
    ?_,eval_decomposition u _ _ hfs,fun j => hpacked _⟩
  have hargs : Fin.cons ((g Q u)^(code f)) (fun j => (g Q u)^(code (fs j))) =
      (fun i => (g Q u)^(a i)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [a]
  rw [hargs]
  exact hr

omit hp [Finite k] [CharP k p] in
theorem recombine_constant {D : ℕ} {Δ : EFormula (Fin (D+1+1))} {u c x : RatFunc k}
    (hu : IsConstant u) (hpacked : ∀ {s y : RatFunc k}, packed.Realize ![s,y,u] → IsConstant y)
    (h : (evalFormula D Δ packed).Realize ![c,x,u]) : IsConstant x := by
  obtain ⟨cs,xs,_,hx,hw⟩ := (evalFormula_iff ..).mp h
  choose a ha using fun i => hpacked (hw i)
  obtain ⟨b,rfl⟩ := hu
  exact ⟨∑ j : Fin D, b^(j:ℕ)*a j,by simp [hx,ha]⟩

/-- The evaluation formula from (2.9), with argument order c,x,u. -/
def evaluation (p ℓ Q : ℕ) [Fact p.Prime] (Φ : BinaryFormula) (F : EFormula (Fin 3)) :=
  evalFormula (Q*Pasten.lambda p) (Arithmetic.interpreted p ℓ Q Φ F (Δ_formula p Q))
    (packedTest p ℓ Q Φ F)

theorem evaluation_sound (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 25≤Q)
    (hF : IsDirectedFrob p F) {u c x : RatFunc k} (hu : ¬IsConstant u) {d : ℕ} {P : Place k}
    (mark : Arithmetic.Marked p Q u d P) (h : (evaluation p ℓ Q Φ F).Realize ![c,x,u]) :
    ∃ f : Polynomial (ZMod p), P.val c=P.val (g Q u)^(code f) ∧ x=primeEval p f u :=
  recombine_sound hΦ hQp hQ hF Δ_formula_iff hu mark (packedTest_sound hΦ hQp hQ hF hu mark) h

/-- The same decoding conclusion at any simple zero specified in Definition 2.11. -/
theorem evaluation_sound_at_simple_zero (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q)
    (hQ : 25≤Q) (hF : IsDirectedFrob p F) {u v c x : RatFunc k} (hu : ¬IsConstant u)
    {d : ℕ} (hv : v^(p^d)=u) (hs : ¬HasRootAtDepth p v 1) (P : Place k)
    (hP : P.val (g Q v)=WithZero.exp (-1 : ℤ))
    (h : (evaluation p ℓ Q Φ F).Realize ![c,x,u]) :
    ∃ f : Polynomial (ZMod p), P.val c=P.val (g Q u)^(code f) ∧ x=primeEval p f u :=
  evaluation_sound hΦ hQp hQ hF hu ((Arithmetic.marked_iff_simple_zero (by omega)).mpr ⟨v,hv,hs,hP⟩) h

theorem evaluation_complete (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 25≤Q)
    (hF : IsDirectedFrob p F) {u : RatFunc k} (hu : ¬IsConstant u) (f : Polynomial (ZMod p)) :
    (evaluation p ℓ Q Φ F).Realize ![(g Q u)^(code f),primeEval p f u,u] :=
  recombine_complete hΦ hQp hQ hF Δ_formula_iff hu (packedTest_complete hΦ hQp hQ hF hu) f

theorem evaluation_constant (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 25≤Q)
    (hF : IsDirectedFrob p F) {c x u : RatFunc k} (hu : IsConstant u)
    (h : (evaluation p ℓ Q Φ F).Realize ![c,x,u]) : IsConstant x :=
  recombine_constant hu (packedTest_constant hΦ hQp hQ hF hu) h

/-- The polynomial is independent of which admissible place is used to
read the code. This follows from the transcendence of u. -/
theorem evaluation_unique (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 25≤Q)
    (hF : IsDirectedFrob p F) {u c x : RatFunc k} (hu : ¬IsConstant u)
    (h : (evaluation p ℓ Q Φ F).Realize ![c,x,u]) :
    ∃! f : Polynomial (ZMod p), x=primeEval p f u ∧
      ∀ {d : ℕ} {P : Place k}, Arithmetic.Marked p Q u d P → P.val c=P.val (g Q u)^(code f) := by
  obtain ⟨d,P,mark⟩ := Arithmetic.exists_marked (p := p) hu hQp (by omega)
  obtain ⟨f,_,hf⟩ := evaluation_sound hΦ hQp hQ hF hu mark h
  refine ⟨f,⟨hf,?_⟩,fun g hg => primePolyEval_injective hu (hg.1.symm.trans hf)⟩
  intro e R hr
  obtain ⟨g,hg,he⟩ := evaluation_sound hΦ hQp hQ hF hu hr h
  exact (primePolyEval_injective hu (he.symm.trans hf) : g=f) ▸ hg

/-- Existentially quantifying the code defines the prime-field polynomial
ring for every nonconstant parameter. -/
theorem exists_evaluation_iff (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 25≤Q)
    (hF : IsDirectedFrob p F) {u x : RatFunc k} (hu : ¬IsConstant u) :
    (∃ c : RatFunc k, (evaluation p ℓ Q Φ F).Realize ![c,x,u]) ↔ InPrimePolyRing p x u := by
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨f,⟨hf,_⟩,_⟩ := evaluation_unique hΦ hQp hQ hF hu h
    exact ⟨f,hf.symm⟩
  · rintro ⟨f,rfl⟩
    exact ⟨_,evaluation_complete hΦ hQp hQ hF hu f⟩

end
end Fpt.Encoding
