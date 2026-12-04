import Fpt.Section01.PowerBasisCodes
import Fpt.Section01.Definability
import Mathlib.Tactic.FinCases

/-! An existential formula reassembling a fixed number of coordinates
using a named generator and a named indeterminate. It works both in the
polynomial ring and in its fraction field. -/
namespace Fpt.PowerBasisCodes
noncomputable section
open MvPolynomial
variable {n d : ℕ}

private abbrev Free (n : ℕ) := Fin n ⊕ Bool
private abbrev Full (n d : ℕ) := Free n ⊕ (Fin (n*d) ⊕ Fin (n*d))
private def codeIndex (j : Fin (n*d)) : Full n d := .inr (.inl j)
private def valueIndex (j : Fin (n*d)) : Full n d := .inr (.inr j)
private def parameter (b : Bool) : Full n d := .inl (.inr b)
private def input (j : Fin n) : Full n d := .inl (.inl j)

/-- This formula checks the numerical predicate, evaluates each prime-field
coordinate, and reconstructs the input polynomials in the named power basis. -/
theorem coordinateFormula (K : Type) [CommRing K] (n d : ℕ)
    (E : EFormula (Fin 3)) (H : EFormula (Fin (n*d+1))) :
    ∃ χ : EFormula (Fin n ⊕ Bool), ∀ v : Fin n ⊕ Bool → K, χ.Realize v ↔
      ∃ c y : Fin (n*d) → K, H.Realize (Fin.snoc c (v (.inr false))) ∧
        (∀ j, E.Realize ![c j,y j,v (.inr false)]) ∧
        ∀ i, v (.inl i) = ∑ j : Fin d, (v (.inr true))^(j:ℕ) * y (PowerBasisCodes.index i j) := by
  let e : (Full n d → K) → Prop := fun v => ∀ j, E.Realize ![v (codeIndex j),v (valueIndex j),v (parameter false)]
  have he : ExDef e := by
    apply ExDef.allFinite
    intro j
    let t : Fin 3 → Full n d := ![codeIndex j,valueIndex j,parameter false]
    have h : ExDef (fun w : Fin 3 → K => E.Realize w) := ⟨E,fun _ => Iff.rfl⟩
    apply (h.reindex t).congr
    intro v
    apply iff_of_eq
    apply congrArg E.Realize
    funext b
    fin_cases b <;> rfl
  let a : (Full n d → K) → Prop := fun v => H.Realize (Fin.snoc (v ∘ codeIndex) (v (parameter false)))
  have ha : ExDef a := by
    let t : Fin (n*d+1) → Full n d := Fin.snoc codeIndex (parameter false)
    have h : ExDef (fun w : Fin (n*d+1) → K => H.Realize w) := ⟨H,fun _ => Iff.rfl⟩
    apply (h.reindex t).congr
    intro v
    apply iff_of_eq
    apply congrArg H.Realize
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [t]
  let b : (Full n d → K) → Prop := fun v => ∀ i, v (input i) =
    ∑ j : Fin d, (v (parameter true))^(j:ℕ) * v (valueIndex (PowerBasisCodes.index i j))
  have hb : ExDef b := by
    apply ExDef.allFinite
    intro i
    apply (ExDef.equal (X (input i)) (∑ j : Fin d, (X (parameter true))^(j:ℕ) * X (valueIndex (PowerBasisCodes.index i j)))).congr
    intro v
    simp
  obtain ⟨χ,hχ⟩ := ExDef.exFinite (ha.conj (he.conj hb))
  refine ⟨χ,fun v => (hχ v).trans ?_⟩
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w ∘ Sum.inl,w ∘ Sum.inr,hw⟩
  · rintro ⟨c,y,hw⟩
    exact ⟨Sum.elim c y,hw⟩

end
end Fpt.PowerBasisCodes
