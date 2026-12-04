import Fpt.References.DDF

/-! The single-equation reduction with free parameters. The supplied polynomial
in two distinguished variables must vanish precisely at the origin; it may use
the other free variables as coefficients. -/
noncomputable section
namespace Fpt.SingleEquation
open MvPolynomial DDF
variable {α : Type} {K : Type*} [CommRing K]

abbrev Norm (α : Type) := Term (Fin 2 ⊕ α)

def Anisotropic (N : Norm α) (v : α → K) : Prop :=
  ∀ x y : K, eval₂Hom (Int.castRingHom K) (Sum.elim ![x,y] v) N = 0 ↔ x = 0 ∧ y = 0

private def leftTerm (e f : Equation α) : Term (α ⊕ Fin (e.witnesses + f.witnesses)) :=
  rename (Sum.map id (Fin.castAdd f.witnesses)) e.poly

private def rightTerm (e f : Equation α) : Term (α ⊕ Fin (e.witnesses + f.witnesses)) :=
  rename (Sum.map id (Fin.natAdd e.witnesses)) f.poly

private def combine (N : Norm α) (isAnd : Bool) (e f : Equation α) : Equation α :=
  ⟨_, if isAnd then bind₁ (Sum.elim ![leftTerm e f, rightTerm e f] (X ∘ Sum.inl)) N
    else leftTerm e f * rightTerm e f⟩

private theorem left_eval (e f : Equation α) (v : α → K)
    (w : Fin (e.witnesses+f.witnesses) → K) :
    eval₂Hom (Int.castRingHom K) (Sum.elim v w) (leftTerm e f) =
      eval₂Hom (Int.castRingHom K) (Sum.elim v (w ∘ Fin.castAdd _)) e.poly := by
  rw [leftTerm, eval₂Hom_rename]
  congr 2
  funext i
  cases i <;> rfl

private theorem right_eval (e f : Equation α) (v : α → K)
    (w : Fin (e.witnesses+f.witnesses) → K) :
    eval₂Hom (Int.castRingHom K) (Sum.elim v w) (rightTerm e f) =
      eval₂Hom (Int.castRingHom K) (Sum.elim v (w ∘ Fin.natAdd _)) f.poly := by
  rw [rightTerm, eval₂Hom_rename]
  congr 2
  funext i
  cases i <;> rfl

private theorem combine_iff [IsDomain K] (N : Norm α) (b : Bool) (e f : Equation α)
    (v : α → K) (h : Anisotropic N v) : (combine N b e f).Holds v ↔
    if b then e.Holds v ∧ f.Holds v else e.Holds v ∨ f.Holds v := by
  cases b with
  | false =>
    change (∃ w : Fin (e.witnesses + f.witnesses) → K,
       eval₂Hom (Int.castRingHom K) (Sum.elim v w) (leftTerm e f * rightTerm e f) = 0) ↔
       e.Holds v ∨ f.Holds v
    simp only [map_mul, mul_eq_zero, left_eval, right_eval, Equation.Holds]
    constructor
    · rintro ⟨w, h₁|h₂⟩
      · exact Or.inl ⟨_, h₁⟩
      · exact Or.inr ⟨_, h₂⟩
    · rintro (⟨a, ha⟩|⟨b, hb⟩)
      · exact ⟨Fin.addCases a (fun _ => 0), Or.inl (by simpa [Function.comp_def] using ha)⟩
      · exact ⟨Fin.addCases (fun _ => 0) b, Or.inr (by simpa [Function.comp_def] using hb)⟩
  | true =>
    change (∃ w : Fin (e.witnesses + f.witnesses) → K,
       eval₂Hom (Int.castRingHom K) (Sum.elim v w)
         (bind₁ (Sum.elim ![leftTerm e f, rightTerm e f] (X ∘ Sum.inl)) N) = 0) ↔ e.Holds v ∧ f.Holds v
    have eq (w : Fin (e.witnesses+f.witnesses) → K) :
        (fun i => eval₂Hom (Int.castRingHom K) (Sum.elim v w)
           (Sum.elim ![leftTerm e f, rightTerm e f] (X ∘ Sum.inl) i)) =
        Sum.elim ![eval₂Hom (Int.castRingHom K) (Sum.elim v w) (leftTerm e f),
                    eval₂Hom (Int.castRingHom K) (Sum.elim v w) (rightTerm e f)] v := by
      funext i
      rcases i with i|i
      · fin_cases i <;> rfl
      · simp [Function.comp_def]
    simp only [eval₂Hom_bind₁, eq, h _ _, left_eval, right_eval, Equation.Holds]
    constructor
    · rintro ⟨w, h₁,h₂⟩
      exact ⟨⟨_, h₁⟩,⟨_, h₂⟩⟩
    · rintro ⟨⟨a, ha⟩,⟨b, hb⟩⟩
      exact ⟨Fin.addCases a b, by simpa [Function.comp_def] using And.intro ha hb⟩

private def pack (N : Norm α) (neq : Term α → Term α → Equation α)
    (φ : MatrixFormula α) (positive : Bool) : Equation α :=
  match φ with
  | .eqn s t => if positive then .equal s t else neq s t
  | .neg ψ => pack N neq ψ (!positive)
  | .conj ψ χ => combine N positive (pack N neq ψ positive) (pack N neq χ positive)
  | .disj ψ χ => combine N (!positive) (pack N neq ψ positive) (pack N neq χ positive)

private theorem pack_iff [IsDomain K] (N : Norm α) (neq : Term α → Term α → Equation α)
    (v : α → K) (hN : Anisotropic N v)
    (hneq : ∀ s t, (neq s t).Holds v ↔ ¬(MatrixFormula.eqn s t).Realize v)
    (φ : MatrixFormula α) (b : Bool) :
    (pack N neq φ b).Holds v ↔ if b then φ.Realize v else ¬φ.Realize v := by
  classical
  induction φ generalizing b with
  | eqn s t => cases b <;> simp [pack,hneq]
  | neg ψ ih => cases b <;> simp [pack, ih, MatrixFormula.Realize]
  | conj ψ χ hψ hχ =>
    cases b <;> simp [pack, combine_iff _ _ _ _ _ hN, hψ, hχ, MatrixFormula.Realize]
    tauto
  | disj ψ χ hψ hχ =>
    cases b <;> simp [pack, combine_iff _ _ _ _ _ hN, hψ, hχ, MatrixFormula.Realize]

private def liftNorm {m : ℕ} (N : Norm α) : Norm (α ⊕ Fin m) :=
  rename (Sum.map id Sum.inl) N

private theorem lift_anisotropic {m : ℕ} (N : Norm α) (v : α → K) (w : Fin m → K)
    (hN : Anisotropic N v) : Anisotropic (liftNorm N) (Sum.elim v w) := by
  intro x y
  rw [liftNorm, eval₂Hom_rename]
  have hev : Sum.elim ![x,y] (Sum.elim v w) ∘ Sum.map id Sum.inl = Sum.elim ![x,y] v := by
    funext i
    cases i <;> rfl
  rw [hev]
  exact hN x y

private def flatten {m : ℕ} (e : Equation (α ⊕ Fin m)) : Equation α :=
  ⟨m + e.witnesses, rename (Sum.elim (Sum.elim Sum.inl (fun i : Fin m => Sum.inr (i.castAdd _)))
    (fun i : Fin e.witnesses => Sum.inr (i.natAdd m))) e.poly⟩

private theorem flatten_iff {m : ℕ} (e : Equation (α ⊕ Fin m)) (v : α → K) :
    (flatten e).Holds v ↔ ∃ w : Fin m → K, e.Holds (Sum.elim v w) := by
  change (∃ w : Fin (m+e.witnesses) → K, eval₂Hom (Int.castRingHom K) (Sum.elim v w)
    (rename _ e.poly) = 0) ↔ _
  simp only [eval₂Hom_rename, Equation.Holds]
  have split (w : Fin (m+e.witnesses) → K) :
      (Sum.elim v w) ∘ Sum.elim (Sum.elim Sum.inl (fun i : Fin m => Sum.inr (i.castAdd e.witnesses)))
        (fun i : Fin e.witnesses => Sum.inr (i.natAdd m)) =
      Sum.elim (Sum.elim v (w ∘ Fin.castAdd _)) (w ∘ Fin.natAdd m) := by
    funext i
    rcases i with (a|b)|c <;> rfl
  simp only [split]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨_,_, hw⟩
  · rintro ⟨a,b,h⟩
    exact ⟨Fin.addCases a b, by simpa [Function.comp_def] using h⟩

/-- Over a domain, an arbitrary polynomial certificate for inequations
works in the same Boolean compression as the inverse certificate in a field. -/
def compressWith (N : Norm α) (φ : EFormula α)
    (neq : Term (α ⊕ Fin φ.witnesses) → Term (α ⊕ Fin φ.witnesses) → Equation (α ⊕ Fin φ.witnesses)) :
    Equation α := flatten (pack (liftNorm N) neq φ.matrix true)

theorem compressWith_iff [IsDomain K] (N : Norm α) (φ : EFormula α) (neq)
    (v : α → K) (hN : Anisotropic N v)
    (hneq : ∀ w : Fin φ.witnesses → K, ∀ s t, (neq s t).Holds (Sum.elim v w) ↔
      ¬(MatrixFormula.eqn s t).Realize (Sum.elim v w)) :
    (compressWith N φ neq).Holds v ↔ φ.Realize v := by
  rw [compressWith,flatten_iff,EFormula.Realize]
  apply exists_congr
  intro w
  simpa using (pack_iff _ neq _ (lift_anisotropic N v w hN) (hneq w) φ.matrix true)

def compress (N : Norm α) (φ : EFormula α) : Equation α :=
  compressWith N φ Equation.unequal

theorem compress_iff {L : Type*} [Field L] (N : Norm α) (φ : EFormula α) (v : α → L) (hN : Anisotropic N v) :
    (compress N φ).Holds v ↔ φ.Realize v :=
  compressWith_iff N φ Equation.unequal v hN (fun w s t => Equation.holds_unequal s t (Sum.elim v w))

end Fpt.SingleEquation
