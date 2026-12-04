import Fpt.References.DemeyerArithmetic
import Fpt.References.DemeyerSingleEquation
import Fpt.References.NatHalting
import Fpt.References.PolynomialInputs

/-! The finite-field case of Denef's undecidability theorem for polynomial
rings of positive characteristic, in the language naming T only. The proof
uses literal T^n representatives and an effective substitution in a fixed
single polynomial. -/
namespace Fpt.Denef
noncomputable section
open Encodable Nat.Partrec MvPolynomial

/-- The same computable family of prime-field polynomials gives a halting
reduction for every finite constant field of characteristic p. -/
theorem halting_reduction (p : ℕ) [Fact p.Prime] :
    ∃ f : Code → PolynomialInputs.Input p, Computable f ∧
      ∀ (k : Type) [Field k] [Finite k] [CharP k p] (c : Code),
      (c.eval 0).Dom ↔ PolynomialInputs.SolvableAt (Polynomial.X : Polynomial k) (f c) := by
  obtain ⟨H,hH⟩ := DemeyerNative.numerical p NatHalting.haltingSet NatHalting.haltingSet_re
  let B := H.call ![(X 1 : Term (Fin 2)),X 0]
  let e := Demeyer.compress (0 : Fin 2) B
  obtain ⟨l,hl⟩ := PolynomialInputs.represent e.poly
  refine ⟨fun c => PolynomialInputs.specialize p l (encode c),
    ((PolynomialInputs.specialize_prim p l).comp Primrec.encode).to_comp,?_⟩
  intro k _ _ _ c
  let t := (Polynomial.X : Polynomial k)
  let v : Fin 1 → Polynomial k := fun _ => t^encode c
  have he : (fun i => eval₂Hom (Int.castRingHom (Polynomial k)) ![t,t^encode c] (![X 1,X 0] i)) = Fin.snoc v t := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [Fin.snoc_last]
      simp
    · rw [Fin.snoc_castSucc]
      fin_cases i
      simp [v]
  rw [PolynomialInputs.specialize_at_iff p _ e l hl]
  change (c.eval 0).Dom ↔ (Demeyer.compress _ B).Holds ![t,t^encode c]
  rw [Demeyer.compress_iff (0 : Fin 2) B ![t,t^encode c] rfl]
  change (c.eval 0).Dom ↔ (H.call _).Realize _
  rw [EFormula.realize_call,he,hH]
  constructor
  · intro hc
    exact ⟨fun _ => encode c,fun _ => rfl,c,rfl,hc⟩
  · rintro ⟨w,hw,d,hd,hh⟩
    have h := congrArg Polynomial.natDegree (hw 0)
    have hcode : encode c = w 0 := by simpa [t,v] using h
    exact encode_injective (hd.trans hcode.symm) ▸ hh

theorem polynomial_ring_undecidable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p] :
    ¬ComputablePred (PolynomialInputs.SolvableAt (Polynomial.X : Polynomial k) (p := p)) ∧
    ¬ComputablePred (PolynomialInputs.TruthAt (Polynomial.X : Polynomial k) (p := p)) := by
  obtain ⟨f,hf,h⟩ := halting_reduction p
  have r : (fun c : Code => (c.eval 0).Dom) ≤₀ PolynomialInputs.SolvableAt (Polynomial.X : Polynomial k) (p := p) :=
    ⟨f,hf,h k⟩
  have hd : ¬ComputablePred (PolynomialInputs.SolvableAt (Polynomial.X : Polynomial k) (p := p)) := fun h =>
    ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible r h)
  exact ⟨hd,fun hh => hd (ComputablePred.computable_of_manyOneReducible (PolynomialInputs.reduces_truthAt _ _) hh)⟩

end
end Fpt.Denef
