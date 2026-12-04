import Fpt.FormulaOperations

/-! Closure lemmas used in the proofs of the computability corollaries.
The quantifier domain of `exFinite` is a finite tuple of ordinary field elements.
The index enumeration does not introduce constants into the ring language. -/
noncomputable section
namespace Fpt

/-- Existential definability in a fixed ring, with exactly the indicated free variables. -/
def ExDef {K α : Type} [CommRing K] (s : (α → K) → Prop) : Prop :=
  ∃ φ : EFormula α, ∀ v, φ.Realize v ↔ s v

namespace ExDef
open MvPolynomial
variable {K α β ι : Type} [CommRing K]
variable {s t : (α → K) → Prop}

theorem congr (h : ExDef s) {r : (α → K) → Prop} (hr : ∀ v, s v ↔ r v) : ExDef r := by
  obtain ⟨φ,hφ⟩ := h
  exact ⟨φ, fun v => (hφ v).trans (hr v)⟩

theorem equal (p r : Term α) : ExDef (fun v : α → K =>
    eval₂Hom (Int.castRingHom K) v p = eval₂Hom (Int.castRingHom K) v r) :=
  ⟨.atom p r, EFormula.realize_atom p r⟩

theorem unequal (p r : Term α) : ExDef (fun v : α → K =>
    eval₂Hom (Int.castRingHom K) v p ≠ eval₂Hom (Int.castRingHom K) v r) :=
  ⟨.neAtom p r, EFormula.realize_neAtom p r⟩

theorem truth : ExDef (fun _ : α → K => True) :=
  (equal (K := K) (0 : Term α) 0).congr (fun _ => by simp)

theorem conj (hs : ExDef s) (ht : ExDef t) : ExDef (fun v => s v ∧ t v) := by
  obtain ⟨φ,hφ⟩ := hs
  obtain ⟨ψ,hψ⟩ := ht
  exact ⟨φ.conj ψ, fun v => (EFormula.realize_conj ..).trans (and_congr (hφ v) (hψ v))⟩

theorem disj (hs : ExDef s) (ht : ExDef t) : ExDef (fun v => s v ∨ t v) := by
  obtain ⟨φ,hφ⟩ := hs
  obtain ⟨ψ,hψ⟩ := ht
  exact ⟨φ.disj ψ, fun v => (EFormula.realize_disj ..).trans (or_congr (hφ v) (hψ v))⟩

theorem subst (hs : ExDef s) (g : α → Term β) :
    ExDef (fun v : β → K => s (fun i => eval₂Hom (Int.castRingHom K) v (g i))) := by
  obtain ⟨φ,hφ⟩ := hs
  exact ⟨φ.call g, fun v => (EFormula.realize_call ..).trans (hφ _)⟩

theorem reindex (hs : ExDef s) (g : α → β) : ExDef (fun v : β → K => s (v ∘ g)) :=
  (hs.subst (X ∘ g)).congr fun _ => by simp [Function.comp_def]

theorem qf (φ : MatrixFormula α) : ExDef (fun v : α → K => φ.Realize v) := by
  refine ⟨⟨0, φ.rename Sum.inl⟩, ?_⟩
  intro v
  simp [EFormula.Realize, Function.comp_def]

theorem allFinite [Finite ι] (r : ι → (α → K) → Prop) (h : ∀ i, ExDef (r i)) :
    ExDef (fun v => ∀ i, r i v) := by
  classical
  let := Fintype.ofFinite ι
  have hall (l : List ι) : ExDef (fun v => ∀ i ∈ l, r i v) := by
    induction l with
    | nil => exact truth.congr (fun _ => by simp)
    | cons a l ih => exact ((h a).conj ih).congr (fun _ => by simp)
  exact (hall (Finset.univ.toList)).congr fun _ => by simp

theorem exFinite [Finite ι] {r : (α ⊕ ι → K) → Prop} (h : ExDef r) :
    ExDef (fun v => ∃ w : ι → K, r (Sum.elim v w)) := by
  classical
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  obtain ⟨φ,hφ⟩ := h.reindex (Sum.map id e)
  refine ⟨φ.quantify, fun v => (EFormula.realize_quantify ..).trans ?_⟩
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w ∘ e, ?_⟩
    convert (hφ _).mp hw using 2
    funext i
    cases i <;> rfl
  · rintro ⟨w, hw⟩
    refine ⟨w ∘ e.symm, (hφ _).mpr ?_⟩
    convert hw using 2
    funext i
    cases i <;> simp [Function.comp_def]

end ExDef

theorem endomorphism_preserves {K α : Type} [Field K] {s : (α → K) → Prop} (h : ExDef s)
    (σ : K →+* K) {v : α → K} (hv : s v) : s (σ ∘ v) := by
  obtain ⟨φ,hφ⟩ := h
  exact (hφ _).mp (φ.map_realize σ σ.injective ((hφ _).mpr hv))

end Fpt
