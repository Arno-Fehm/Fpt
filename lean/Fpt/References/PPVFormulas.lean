import Fpt.References.PPV

/-! Positive existential operations in the arithmetic language of
Pasten–Pheidas–Vidaux. Prenex witnesses are tracked explicitly. -/

namespace Fpt.PPV
variable {α β : Type}

def AddTerm.substitute (f : α → AddTerm β) : AddTerm α → AddTerm β
  | .var i => f i
  | .zero => .zero
  | .one => .one
  | .add s t => .add (s.substitute f) (t.substitute f)

@[simp] theorem AddTerm.eval_substitute (s : AddTerm α) (f : α → AddTerm β) (v : β → ℕ) :
    (s.substitute f).eval v = s.eval (fun a => (f a).eval v) := by
  induction s <;> simp [AddTerm.substitute, AddTerm.eval, *]

def PositiveMatrix.substitute (f : α → AddTerm β) : PositiveMatrix α → PositiveMatrix β
  | .eqn s t => .eqn (s.substitute f) (t.substitute f)
  | .pdiv s t => .pdiv (s.substitute f) (t.substitute f)
  | .conj g h => .conj (g.substitute f) (h.substitute f)
  | .disj g h => .disj (g.substitute f) (h.substitute f)

@[simp] theorem PositiveMatrix.realize_substitute (s : PositiveMatrix α) (f : α → AddTerm β)
    (p : ℕ) (v : β → ℕ) :
    (s.substitute f).Realize p v ↔ s.Realize p (fun a => (f a).eval v) := by
  induction s <;> simp [PositiveMatrix.substitute, PositiveMatrix.Realize, *]

def PositiveMatrix.rename (f : α → β) (s : PositiveMatrix α) :=
  s.substitute (fun a => .var (f a))

@[simp] theorem PositiveMatrix.realize_rename (s : PositiveMatrix α) (f : α → β)
    (p : ℕ) (v : β → ℕ) : (s.rename f).Realize p v ↔ s.Realize p (v ∘ f) := by
  simp [PositiveMatrix.rename, AddTerm.eval,Function.comp_def]

namespace PositiveFormula

def atom (s : PositiveMatrix α) : PositiveFormula α := ⟨0,s.rename Sum.inl⟩

@[simp] theorem realize_atom (s : PositiveMatrix α) (p : ℕ) (v : α → ℕ) :
    (atom s).Realize p v ↔ s.Realize p v := by
  simp [atom, Realize, Function.comp_def]

def call (f : PositiveFormula α) (t : α → AddTerm β) : PositiveFormula β :=
  ⟨f.witnesses, f.matrix.substitute (Sum.elim
    (fun a => (t a).substitute (fun b => .var (.inl b))) (fun j => .var (.inr j)))⟩

@[simp] theorem realize_call (f : PositiveFormula α) (t : α → AddTerm β)
    (p : ℕ) (v : β → ℕ) :
    (f.call t).Realize p v ↔ f.Realize p (fun a => (t a).eval v) := by
  unfold call Realize
  apply exists_congr
  intro w
  rw [PositiveMatrix.realize_substitute]
  apply iff_of_eq
  congr 1
  funext j
  cases j <;> simp [AddTerm.eval]

def conj (f g : PositiveFormula α) : PositiveFormula α :=
  ⟨f.witnesses+g.witnesses,.conj (f.matrix.rename (Sum.map id (Fin.castAdd _)))
    (g.matrix.rename (Sum.map id (Fin.natAdd _)))⟩

@[simp] theorem realize_conj (f g : PositiveFormula α) (p : ℕ) (v : α → ℕ) :
    (f.conj g).Realize p v ↔ f.Realize p v ∧ g.Realize p v := by
  unfold conj Realize
  simp only [PositiveMatrix.Realize, PositiveMatrix.realize_rename]
  have split {m n : ℕ} (w : Fin n → ℕ) (i : Fin m → Fin n) :
      (Sum.elim v w) ∘ Sum.map id i = Sum.elim v (w ∘ i) := by
    funext x
    cases x <;> rfl
  simp only [split]
  constructor
  · rintro ⟨w,hf,hg⟩
    exact ⟨⟨_,hf⟩,⟨_,hg⟩⟩
  · rintro ⟨⟨w,hw⟩,⟨t,ht⟩⟩
    exact ⟨Fin.addCases w t,by simpa [Function.comp_def] using And.intro hw ht⟩

def quantify {n : ℕ} (f : PositiveFormula (α ⊕ Fin n)) : PositiveFormula α :=
  ⟨n+f.witnesses,f.matrix.rename (Sum.elim
    (Sum.elim Sum.inl (fun i => .inr (i.castAdd f.witnesses))) (fun j => .inr (j.natAdd n)))⟩

@[simp] theorem realize_quantify {n : ℕ} (f : PositiveFormula (α ⊕ Fin n)) (p : ℕ)
    (v : α → ℕ) : f.quantify.Realize p v ↔ ∃ w : Fin n → ℕ, f.Realize p (Sum.elim v w) := by
  unfold quantify Realize
  simp only [PositiveMatrix.realize_rename]
  have split (w : Fin (n+f.witnesses) → ℕ) : (Sum.elim v w) ∘ Sum.elim
      (Sum.elim Sum.inl (fun i : Fin n => .inr (i.castAdd f.witnesses)))
      (fun j => .inr (j.natAdd n)) =
      Sum.elim (Sum.elim v (w ∘ Fin.castAdd _)) (w ∘ Fin.natAdd n) := by
    funext x
    rcases x with (i|j)|k <;> rfl
  simp only [split]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨_,_,hw⟩
  · rintro ⟨w,t,ht⟩
    exact ⟨Fin.addCases w t, by simpa [Function.comp_def] using ht⟩

end PositiveFormula

def leFormula (s t : AddTerm α) : PositiveFormula α :=
  let lift := fun a : AddTerm α => a.substitute (fun i => (.var (.inl i) : AddTerm (α ⊕ Fin 1)))
  (PositiveFormula.atom (.eqn (.add (lift s) (.var (.inr 0))) (lift t))).quantify

@[simp] theorem realize_le (s t : AddTerm α) (p : ℕ) (v : α → ℕ) :
    (leFormula s t).Realize p v ↔ s.eval v ≤ t.eval v := by
  simp only [leFormula, PositiveFormula.realize_quantify,PositiveFormula.realize_atom,
    PositiveMatrix.Realize,AddTerm.eval,AddTerm.eval_substitute]
  constructor
  · rintro ⟨w,h⟩
    exact Nat.le.intro h
  · rintro h
    obtain ⟨w,hw⟩ := Nat.le.dest h
    exact ⟨fun _ => w,hw⟩

def pPower (s : AddTerm α) := PositiveFormula.atom (.pdiv .one s)
def multiple (s t : AddTerm α) := (leFormula s t).conj (PositiveFormula.atom (.pdiv s t))

@[simp] theorem realize_pPower (s : AddTerm α) (p : ℕ) (v : α → ℕ) :
    (pPower s).Realize p v ↔ ∃ i : ℕ, s.eval v = p^i := by
  simp only [pPower,PositiveFormula.realize_atom, PositiveMatrix.Realize,AddTerm.eval]
  constructor
  · rintro (⟨i,hi⟩|⟨i,hi⟩)
    · exact ⟨i, by simpa using hi⟩
    · have := Nat.eq_one_of_dvd_one (show s.eval v ∣ 1 from ⟨_,hi⟩)
      exact ⟨0,by simpa using this⟩
  · rintro ⟨i,hi⟩
    exact Or.inl ⟨i,by simpa using hi⟩

@[simp] theorem realize_multiple (s t : AddTerm α) {p : ℕ} (hp : 0 < p) (v : α → ℕ) :
    (multiple s t).Realize p v ↔ ∃ j : ℕ, t.eval v = s.eval v * p^j := by
  simp only [multiple,PositiveFormula.realize_conj,PositiveFormula.realize_atom,
    PositiveMatrix.Realize,realize_le]
  constructor
  · rintro ⟨h,h'⟩
    exact (oriented_of_pDiv hp h).mp h'
  · rintro ⟨j,hj⟩
    exact ⟨hj ▸ Nat.le_mul_of_pos_right _ (pow_pos hp j),Or.inl ⟨j,hj⟩⟩

end Fpt.PPV
