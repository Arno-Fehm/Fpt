import Fpt.Section01.Consequences
import Fpt.References.DDF

/-! Restriction of variables to the polynomial ring in an unnamed generator.
This is the reduction on formulas in Section 1.1. It also applies with a
named generator over an arbitrary extension of the prime field. -/

namespace Fpt.Relativization
noncomputable section
open MvPolynomial
variable {α : Type} {K : Type*} [CommRing K]

private def qf (η : MatrixFormula α) : EFormula α := ⟨0, η.rename Sum.inl⟩

@[simp] private theorem qf_iff (η : MatrixFormula α) (v : α → K) :
    (qf η).Realize v ↔ η.Realize v := by
  simp [qf, EFormula.Realize, Function.comp_def]

private def every (l : List (EFormula α)) : EFormula α :=
  l.foldr EFormula.conj (.atom 0 0)

@[simp] private theorem every_iff (l : List (EFormula α)) (v : α → K) :
    (every l).Realize v ↔ ∀ f ∈ l, f.Realize v := by
  induction l with
  | nil => simp [every]
  | cons f l ih => change (f.conj (every l)).Realize v ↔ _; simp [ih]

private def guard {m} (φ : BinaryFormula) (j : Fin m) : EFormula (Fin 1 ⊕ Fin m) :=
  φ.call ![X (.inr j), X (.inl 0)]

@[simp] private theorem guard_iff {m} (φ : BinaryFormula) (j : Fin m) (u : Fin 1 → K)
    (z : Fin m → K) : (guard φ j).Realize (Sum.elim u z) ↔ φ.Holds (z j) (u 0) := by
  rw [guard, EFormula.realize_call]
  apply iff_of_eq
  congr 1
  funext i
  fin_cases i <;> simp

/-- Relativize every bound variable of ψ to φ(z,u). The generator stays free. -/
def named (φ : BinaryFormula) (ψ : EFormula (Fin 1)) : EFormula (Fin 1) :=
  ((every (List.ofFn (guard (m := ψ.witnesses) φ))).conj (qf ψ.matrix)).quantify

theorem named_iff (φ : BinaryFormula) (ψ : EFormula (Fin 1)) (u : Fin 1 → K) :
    (named φ ψ).Realize u ↔ ∃ z : Fin ψ.witnesses → K,
      (∀ j, φ.Holds (z j) (u 0)) ∧ ψ.matrix.Realize (Sum.elim u z) := by
  simp [named]

/-- Restricting to the image of an embedding recovers precisely the existential
theory of its domain, with the corresponding named element. -/
theorem named_image {R : Type*} [CommRing R] (i : R →+* K) (hi : Function.Injective i)
    (φ : BinaryFormula) (ψ : EFormula (Fin 1)) (t : R)
    (hr : ∀ z, φ.Holds z (i t) ↔ ∃ a : R, i a = z) :
    (named φ ψ).Realize (fun _ => i t) ↔ ψ.Realize (fun _ => t) := by
  rw [named_iff]
  constructor
  · rintro ⟨z,hz,hm⟩
    choose w hw using fun j => (hr _).mp (hz j)
    refine ⟨w, (ψ.matrix.realize_congr i hi _).mp ?_⟩
    have h : i ∘ Sum.elim (fun _ : Fin 1 => t) w = Sum.elim (fun _ => i t) z := by
      funext j
      cases j with
      | inl j => rfl
      | inr j => exact hw j
    rwa [h]
  · rintro ⟨w,hw⟩
    refine ⟨i ∘ w, fun j => (hr _).mpr ⟨w j, rfl⟩, ?_⟩
    have h : i ∘ Sum.elim (fun _ : Fin 1 => t) w =
        Sum.elim (fun _ => i t) (i ∘ w) := by funext j; cases j <;> rfl
    rw [← h]
    exact (ψ.matrix.realize_congr i hi _).mpr hw

theorem polynomial_image {k : Type} [Field k] (φ : BinaryFormula) (ψ : EFormula (Fin 1))
    (u : RatFunc k) (hu : Transcendental k u)
    (hr : ∀ z, φ.Holds z u ↔ InPolyRing z u) :
    (named φ ψ).Realize (fun _ => u) ↔ ψ.Realize (fun _ => Polynomial.X : Fin 1 → Polynomial k) := by
  let i := (Polynomial.aeval u : Polynomial k →ₐ[k] RatFunc k).toRingHom
  have hx : i Polynomial.X = u := Polynomial.aeval_X u
  simpa only [hx] using named_image i (transcendental_iff_injective.mp hu) φ ψ Polynomial.X
    (fun z => by rw [hx]; exact hr z)

/-- Eliminate the name of the generator by requiring u^q ≠ u and existentially
quantifying u. Both the source and target have integer coefficients. -/
def unnamed (q : ℕ) (φ : BinaryFormula) (ψ : EFormula (Fin 1)) : EFormula (Fin 0) :=
  let g := (EFormula.neAtom ((X 0 : Term (Fin 1)) ^ q) (X 0)).conj (named φ ψ)
  (g.call (fun i => X (Sum.inr i))).quantify

theorem unnamed_iff (q : ℕ) (φ : BinaryFormula) (ψ : EFormula (Fin 1)) :
    (unnamed q φ ψ).Realize (Fin.elim0 : Fin 0 → K) ↔
      ∃ u : K, u ^ q ≠ u ∧ (named φ ψ).Realize (fun _ => u) := by
  simp [unnamed]
  constructor
  · rintro ⟨w,hw,hr⟩
    have h : w = fun _ => w 0 := by funext i; exact congrArg w (Subsingleton.elim i 0)
    exact ⟨w 0,hw,h ▸ hr⟩
  · rintro ⟨u,hu,hr⟩
    exact ⟨fun _ => u,hu,hr⟩

/-- The equivalence of sentences displayed in the proof of Corollary 1.2. -/
theorem finite_field_reduction {p : ℕ} {φ : BinaryFormula} (h : DefinesPolyRing p φ)
    (k : Type) [Field k] [Fintype k] [CharP k p] (ψ : EFormula (Fin 1)) :
    (unnamed (Fintype.card k) φ ψ).Realize (Fin.elim0 : Fin 0 → RatFunc k) ↔
      ψ.Realize (fun _ => Polynomial.X : Fin 1 → Polynomial k) := by
  rw [unnamed_iff]
  constructor
  · rintro ⟨u,hu,hw⟩
    have ht := RatFunc.transcendental_of_ne_C u (mt (DDF.pow_card_eq_iff_constant u).mpr hu)
    exact (polynomial_image φ ψ u ht (fun z => h k z u)).mp hw
  · intro hw
    refine ⟨RatFunc.X, ?_, (polynomial_image φ ψ _ RatFunc.transcendental_X
      (fun z => h k z RatFunc.X)).mpr hw⟩
    intro he
    obtain ⟨a,ha⟩ := (DDF.pow_card_eq_iff_constant _).mp he
    exact Polynomial.X_ne_C a (by simpa using congrArg RatFunc.num ha)

/-- The named version of the same reduction over every algebraic extension of F_p. -/
theorem algebraic_field_reduction {p : ℕ} [Fact p.Prime] {φ : BinaryFormula}
    (h : DefinesPolyRing p φ) (k : Type) [Field k] [CharP k p] [Algebra (ZMod p) k]
    [Algebra.IsAlgebraic (ZMod p) k] (ψ : EFormula (Fin 1)) :
    (named φ ψ).Realize (fun _ => RatFunc.X : Fin 1 → RatFunc k) ↔
      ψ.Realize (fun _ => Polynomial.X : Fin 1 → Polynomial k) :=
  polynomial_image φ ψ _ RatFunc.transcendental_X (fun z => algebraic_constants h k z RatFunc.X)

end
end Fpt.Relativization
