import Fpt.Section01.ArbitraryConstants
import Fpt.References.PolynomialInputs
import Fpt.References.PPVPolynomial
import Fpt.References.NatHalting
import Fpt.References.PastenFractionField

/-! The effective deduction of Corollary 1.6. The single formula for the
halting set is obtained from the machine-checked DPRM theorem. Only its
numerical input is varied in the reduction. -/
namespace Fpt.ArbitraryUndecidability
noncomputable section
open MvPolynomial Encodable Nat.Partrec

/-- A fixed formula which recognizes halting on powers of t in every finite
constant field. The formula has no names except its two displayed inputs. -/
def UniformHalting (p : ℕ) : Prop :=
  ∃ H : EFormula (Fin 2), ∀ (k : Type) [Field k] [Finite k] [CharP k p] (c : Code),
    H.Realize ![(RatFunc.X : RatFunc k),RatFunc.X ^ encode c] ↔ (c.eval 0).Dom

private def firstNorm : SingleEquation.Norm (Fin 2) :=
  X (.inl 0)^2 - X (.inr 0)*X (.inl 1)^2

private theorem firstNorm_ok {k : Type} [Field k] (y : RatFunc k) :
    SingleEquation.Anisotropic firstNorm ![RatFunc.X,y] := by
  intro a b
  convert (quadraticNorm_anisotropic y a b) using 1
  simp [firstNorm,quadraticNorm]

/-- From a uniform finite-field definition one obtains an actual computable
many-one reduction to the named-t polynomial solvability problem in any F(t). -/
theorem reduces_of_uniform {p : ℕ} [Fact p.Prime] (h : UniformHalting p) (F : Type) [Field F]
    [CharP F p] [Algebra (ZMod p) F] :
    (fun c : Code => (c.eval 0).Dom) ≤₀ PolynomialInputs.SolvableAt (RatFunc.X : RatFunc F) (p := p) := by
  obtain ⟨H,hH⟩ := h
  let e := SingleEquation.compress firstNorm H
  obtain ⟨l,hl⟩ := PolynomialInputs.represent e.poly
  refine ⟨fun c => PolynomialInputs.specialize p l (encode c),
    ((PolynomialInputs.specialize_prim p l).comp Primrec.encode).to_comp,?_⟩
  intro c
  let t : RatFunc F := RatFunc.X
  have he : e.Holds ![t,t^encode c] ↔ H.Realize ![t,t^encode c] :=
    SingleEquation.compress_iff firstNorm H _ (firstNorm_ok _)
  rw [PolynomialInputs.specialize_at_iff p t e l hl,he]
  let ψ := H.call ![(X 0 : Term (Fin 1)),X 0 ^ encode c]
  have hor (k : Type) [Field k] :
      ψ.Realize (fun _ => RatFunc.X : Fin 1 → RatFunc k) ↔ H.Realize ![(RatFunc.X : RatFunc k),RatFunc.X^encode c] := by
    change (H.call ![(X 0 : Term (Fin 1)),X 0 ^ encode c]).Realize _ ↔ _
    rw [EFormula.realize_call]
    apply iff_of_eq
    apply congrArg H.Realize
    funext j
    fin_cases j <;> simp
  exact ((hor F).symm.trans (transfer_named_sentence ψ _ (fun k _ _ _ => (hor k).trans (hH k c)) F)).symm

private def guards {α : Type} (l : List (EFormula α)) : EFormula α := l.foldr EFormula.conj (EFormula.atom 0 0)

private theorem guards_iff {α R : Type} [CommRing R] (l : List (EFormula α)) (v : α → R) :
    (guards l).Realize v ↔ ∀ f∈l, f.Realize v := by
  induction l with
  | nil => simp [guards]
  | cons f l ih => change (f.conj (guards l)).Realize v ↔ _; simp [ih]

private def restrictTwo (φ : BinaryFormula) (ψ : EFormula (Fin 2)) : EFormula (Fin 2) :=
  let guard (j : Fin ψ.witnesses) := φ.call ![X (Sum.inr j),X (Sum.inl (0 : Fin 2))]
  ((guards (List.ofFn guard)).conj ⟨0,ψ.matrix.rename Sum.inl⟩).quantify

private theorem restrictTwo_iff {R : Type} [CommRing R] (φ : BinaryFormula) (ψ : EFormula (Fin 2))
    (v : Fin 2 → R) : (restrictTwo φ ψ).Realize v ↔ Fractions.restricted φ ψ (v 0) v := by
  rw [restrictTwo,EFormula.realize_quantify]
  apply exists_congr
  intro w
  have he (j : Fin ψ.witnesses) :
      (fun i => eval₂Hom (Int.castRingHom R) (Sum.elim v w) (![X (Sum.inr j),X (Sum.inl 0)] i)) = ![w j,v 0] := by
    funext i
    fin_cases i <;> simp
  rw [EFormula.realize_conj]
  apply and_congr
  · simp [guards_iff,BinaryFormula.Holds]
    apply forall_congr'
    intro j
    exact iff_of_eq (congrArg φ.Realize (he j))
  · simp [EFormula.Realize,Function.comp_def]

/-- With the witnesses restricted to κ[u], the halting test works at
every nonconstant parameter u. -/
theorem uniform_parameter {p : ℕ} [hp : Fact p.Prime] {φ : BinaryFormula}
    (hmain : DefinesPolyRing p φ) (B : EFormula (Fin 3)) (hB : PPV.PolynomialRing.PolynomialFrobenius p B) :
    ∃ H : EFormula (Fin 2), ∀ (k : Type) [Field k] [Finite k] [CharP k p] (u : RatFunc k),
      ¬IsConstant u → ∀ c : Code, H.Realize ![u,u^encode c] ↔ (c.eval 0).Dom := by
  obtain ⟨θ,hθ⟩ := NatHalting.halting_formula
  let τ := PPV.PolynomialRing.translate B θ
  let g : Fin 1 ⊕ Fin 1 → Term (Fin 2) := Sum.elim (fun _ => X 1) (fun _ => X 0)
  let ψ := τ.call g
  refine ⟨restrictTwo φ ψ, ?_⟩
  intro k _ _ _ u hu c
  let i := (Polynomial.aeval u : Polynomial k →ₐ[k] RatFunc k).toRingHom
  have hi : Function.Injective i := transcendental_iff_injective.mp (transcendental_of_nonconstant hu)
  let v : Fin 2 → Polynomial k := ![Polynomial.X,Polynomial.X^encode c]
  have he : i ∘ v = ![u,u^encode c] := by funext j; fin_cases j <;> simp [i,v]
  have env : (fun j => eval₂Hom (Int.castRingHom (Polynomial k)) v (g j)) =
      Sum.elim (fun _ : Fin 1 => (Polynomial.X : Polynomial k)^encode c) (fun _ : Fin 1 => Polynomial.X) := by
    funext j
    cases j <;> simp [v,g]
  rw [restrictTwo_iff]
  change Fractions.restricted φ ψ u _ ↔ _
  rw [← he,Fractions.restricted_image φ ψ i hi _ _ (fun z => hmain k z u)]
  change (τ.call g).Realize v ↔ _
  rw [EFormula.realize_call,env]
  change (PPV.PolynomialRing.translate B θ).Realize _ ↔ _
  rw [PPV.PolynomialRing.translate_iff B hB θ _ (fun j => pow_ne_zero _ Polynomial.X_ne_zero)]
  have hv : PPV.PolynomialRing.ord ∘ (fun _ : Fin 1 => (Polynomial.X : Polynomial k)^encode c) = fun _ => encode c :=
    funext (fun _ => PPV.PolynomialRing.ord_X_pow _)
  rw [hv]
  exact hθ _ hp.out.one_lt c

/-- At the named indeterminate this supplies the single formula needed
for specialization to arbitrary constant fields. -/
theorem uniform_of_polynomial_frobenius {p : ℕ} [Fact p.Prime] {φ : BinaryFormula}
    (hmain : DefinesPolyRing p φ) (B : EFormula (Fin 3)) (hB : PPV.PolynomialRing.PolynomialFrobenius p B) :
    UniformHalting p := by
  obtain ⟨H,hH⟩ := uniform_parameter hmain B hB
  refine ⟨H, fun k _ _ _ c => hH k RatFunc.X ?_ c⟩
  rintro ⟨a,ha⟩
  exact Polynomial.X_ne_C a (by simpa using congrArg RatFunc.num ha)

theorem named_theory_undecidable {p : ℕ} [Fact p.Prime] {φ : BinaryFormula} (hmain : DefinesPolyRing p φ)
    (B : EFormula (Fin 3)) (hB : PPV.PolynomialRing.PolynomialFrobenius p B)
    (F : Type) [Field F] [CharP F p] [Algebra (ZMod p) F] :
    ¬ComputablePred (PolynomialInputs.TruthAt (RatFunc.X : RatFunc F) (p := p)) := fun h =>
  ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible
    ((reduces_of_uniform (uniform_of_polynomial_frobenius hmain B hB) F).trans (PolynomialInputs.reduces_truthAt _ _)) h)

end
end Fpt.ArbitraryUndecidability
