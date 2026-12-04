import Fpt.References.DDF
import Mathlib.Computability.Reduce
import Mathlib.Data.ZMod.Basic

/-! Effective sparse polynomial inputs for Hilbert's tenth problem. Each input
specifies its number of variables, coefficients in Fin p, and finite lists
of variable/exponent pairs. -/
namespace Fpt.PolynomialInputs
open MvPolynomial
noncomputable section

abbrev Sparse (p : ℕ) := List (Fin p × List (ℕ × ℕ))
abbrev Input (p : ℕ) := ℕ × Sparse p

def vars {K : Type} [Zero K] {n : ℕ} (x : Fin n → K) (i : ℕ) : K :=
  if h : i < n then x ⟨i,h⟩ else 0

def value {K : Type} [CommRing K] {p : ℕ} (x : ℕ → K) (c : Sparse p) : K :=
  (c.map (fun m => (m.1.val : K) * (m.2.map (fun j => x j.1 ^ j.2)).prod)).sum

def Solvable (K : Type) [CommRing K] {p : ℕ} (f : Input p) : Prop :=
  ∃ x : Fin f.1 → K, value (vars x) f.2 = 0

abbrev Skeleton (σ : Type) := List (ℤ × List σ)

def term {σ : Type} (l : Skeleton σ) : Term σ :=
  (l.map (fun a => C a.1 * (a.2.map X).prod)).sum

theorem represent {σ : Type} (f : Term σ) : ∃ l : Skeleton σ, term l = f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨[(a,[])],by simp [term]⟩
  | add f g hf hg =>
    obtain ⟨a,rfl⟩ := hf
    obtain ⟨b,rfl⟩ := hg
    exact ⟨a++b,by simp [term]⟩
  | mul_X f j hf =>
    obtain ⟨a,rfl⟩ := hf
    refine ⟨a.map (fun x => (x.1,x.2++[j])),?_⟩
    induction a with
    | nil => simp [term]
    | cons m a ih =>
      change _ + term (a.map _) = (_+term a)*X j
      rw [ih,add_mul]
      simp [List.map_append,mul_assoc]

private def coeff (p : ℕ) [NeZero p] (a : ℤ) : Fin p :=
  ⟨(a : ZMod p).val, ZMod.val_lt _⟩

private theorem coeff_val (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] [CharP K p] (a : ℤ) :
    ((coeff p a).val : K) = (a : K) := by
  let j := ZMod.castHom (dvd_refl p) K
  have h : (((a : ZMod p).val : ℕ) : ZMod p) = (a : ZMod p) := ZMod.natCast_zmod_val _
  simpa only [map_natCast,map_intCast,coeff] using congrArg j h

private def powers {r} (n : ℕ) : Fin 2 ⊕ Fin r → ℕ × ℕ
  | .inl i => if i = 0 then (0,1) else (0,n)
  | .inr j => (j.val+1,1)

/-- Replace the second free variable by the n-th power of the first.
A fixed input skeleton produces a primitive recursive family of polynomials. -/
def specialize (p : ℕ) [NeZero p] {r} (l : Skeleton (Fin 2 ⊕ Fin r)) (n : ℕ) : Input p :=
  (r+1,l.map (fun a => (coeff p a.1,a.2.map (powers n))))

theorem specialize_prim (p : ℕ) [NeZero p] {r} (l : Skeleton (Fin 2 ⊕ Fin r)) :
    Primrec (specialize p l) := by
  have pp (i : Fin 2 ⊕ Fin r) : Primrec (fun n => powers n i) := by
    rcases i with i|j
    · fin_cases i
      · exact Primrec.const _
      · exact (Primrec.const _).pair Primrec.id
    · exact Primrec.const _
  have pl (m : List (Fin 2 ⊕ Fin r)) : Primrec (fun n => m.map (powers n)) := by
    induction m with
    | nil => exact Primrec.const _
    | cons j m ih => exact Primrec.list_cons.comp (pp j) ih
  have polys (c : Skeleton (Fin 2 ⊕ Fin r)) : Primrec (fun n => c.map (fun a => (coeff p a.1,a.2.map (powers n)))) := by
    induction c with
    | nil => exact Primrec.const _
    | cons m c ih => exact Primrec.list_cons.comp ((Primrec.const _).pair (pl m.2)) ih
  exact (Primrec.const _).pair (polys l)

private theorem power_at {K : Type} [CommRing K] {r} (x : Fin (r+1) → K) (n : ℕ)
    (j : Fin 2 ⊕ Fin r) :
    vars x (powers n j).1 ^ (powers n j).2 = Sum.elim ![x 0,(x 0)^n] (fun i => x i.succ) j := by
  rcases j with j|j
  · fin_cases j <;> simp [powers,vars]
  · simp [powers,vars,show j.val+1 < r+1 from j.succ.isLt]
    rfl

private theorem specialize_eval (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] [CharP K p] {r}
    (l : Skeleton (Fin 2 ⊕ Fin r)) (n : ℕ) (x : Fin (r+1) → K) :
    value (vars x) (specialize p l n).2 =
      eval₂Hom (Int.castRingHom K) (Sum.elim ![x 0,(x 0)^n] (fun i => x i.succ)) (term l) := by
  induction l with
  | nil => simp [value,specialize,term]
  | cons a l ih =>
    let z := Sum.elim ![x 0,(x 0)^n] (fun i : Fin r => x i.succ)
    have prod (m : List (Fin 2 ⊕ Fin r)) :
        ((m.map (powers n)).map (fun j => vars x j.1 ^ j.2)).prod =
        eval₂Hom (Int.castRingHom K) z (m.map X).prod := by
      induction m with
      | nil => simp
      | cons i m hi => simp only [List.map_cons,List.prod_cons,map_mul,hi,eval₂Hom_X',power_at]; rfl
    change (↑(coeff p a.1).val * _ + value (vars x) (specialize p l n).2) = _
    change _ = eval₂Hom _ z (C a.1 * (a.2.map X).prod + term l)
    rw [map_add,map_mul,ih,coeff_val p (K := K),prod]
    simp [z]

theorem specialize_iff (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] [CharP K p]
    (e : DDF.Equation (Fin 2)) (l : Skeleton (Fin 2 ⊕ Fin e.witnesses)) (hl : term l = e.poly) (n : ℕ) :
    Solvable K (specialize p l n) ↔ ∃ u : K, e.Holds ![u,u^n] := by
  change (∃ x : Fin (e.witnesses+1) → K, value (vars x) (specialize p l n).2 = 0) ↔ _
  simp only [specialize_eval,hl]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x 0,fun j => x j.succ,hx⟩
  · rintro ⟨u,w,hw⟩
    exact ⟨Fin.cons u w,by simpa [Fin.cons_zero,Fin.cons_succ] using hw⟩

/-- The first variable is the named generator, when present; all remaining
variables are quantified. -/
def SolvableAt {K : Type} [CommRing K] (t : K) {p : ℕ} (f : Input p) : Prop :=
  ∃ x : Fin f.1 → K, (∀ i, i.val = 0 → x i = t) ∧ value (vars x) f.2 = 0

theorem specialize_at_iff (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] [CharP K p] (t : K)
    (e : DDF.Equation (Fin 2)) (l : Skeleton (Fin 2 ⊕ Fin e.witnesses)) (hl : term l = e.poly) (n : ℕ) :
    SolvableAt t (specialize p l n) ↔ e.Holds ![t,t^n] := by
  change (∃ x : Fin (e.witnesses+1) → K, (∀ i, i.val=0 → x i = t) ∧
    value (vars x) (specialize p l n).2 = 0) ↔ _
  simp only [specialize_eval,hl]
  constructor
  · rintro ⟨x,ht,hx⟩
    exact ⟨fun j => x j.succ,by simpa only [ht 0 rfl] using hx⟩
  · rintro ⟨w,hw⟩
    refine ⟨Fin.cons t w,fun i hi => ?_,by simpa only [Fin.cons_zero,Fin.cons_succ] using hw⟩
    have he : i = 0 := Fin.ext hi
    rw [he,Fin.cons_zero]

/-- Postfix Boolean ring matrices: an atom tests one polynomial for zero,
and the other instructions give negation, conjunction and disjunction. -/
abbrev Instruction (p : ℕ) := Option (Sparse p) ⊕ Bool
abbrev Sentence (p : ℕ) := ℕ × List (Instruction p)

private def step {K : Type} [CommRing K] {p : ℕ} (x : ℕ → K) (s : List Prop) :
    Instruction p → List Prop
  | .inl (some f) => (value x f = 0) :: s
  | .inl none => (¬s.headD False) :: s.tail
  | .inr true => (s.headD False ∧ s.tail.headD False) :: s.tail.tail
  | .inr false => (s.headD False ∨ s.tail.headD False) :: s.tail.tail

def Truth (K : Type) [CommRing K] {p : ℕ} (f : Sentence p) : Prop :=
  ∃ x : Fin f.1 → K, (f.2.foldl (step (vars x)) []).headD False

def TruthAt {K : Type} [CommRing K] (t : K) {p : ℕ} (f : Sentence p) : Prop :=
  ∃ x : Fin f.1 → K, (∀ i, i.val=0 → x i = t) ∧ (f.2.foldl (step (vars x)) []).headD False

def single {p : ℕ} (f : Input p) : Sentence p := (f.1,[Sum.inl (some f.2)])

theorem single_prim (p : ℕ) : Primrec (single (p := p)) :=
  Primrec.fst.pair (Primrec.list_cons.comp
    (Primrec.sumInl.comp (Primrec.option_some.comp Primrec.snd)) (Primrec.const []))

theorem reduces_truth (K : Type) [CommRing K] (p : ℕ) : Solvable K (p := p) ≤₀ Truth K (p := p) :=
  ⟨single,(single_prim p).to_comp,fun _ => Iff.rfl⟩

theorem reduces_truthAt {K : Type} [CommRing K] (t : K) (p : ℕ) :
    SolvableAt t (p := p) ≤₀ TruthAt t (p := p) :=
  ⟨single,(single_prim p).to_comp,fun _ => Iff.rfl⟩

end
end Fpt.PolynomialInputs
