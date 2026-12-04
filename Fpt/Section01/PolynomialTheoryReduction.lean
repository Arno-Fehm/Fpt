import Fpt.Section01.Relativization
import Fpt.References.RingFormulaCodes

/-! The effective relativization in Corollary 1.2. The output is a finite
system of existential ring formulas with shared variables. Each conjunct
stores its actual ring formula and the indices of its arguments. -/

namespace Fpt.Relativization
open MvPolynomial
noncomputable section

namespace SentenceSystem

abbrev Clause := List ℕ × RingFormulaCodes.Code
/-- Number of variables in the first block, a ring matrix with its second
block of variables, and additional existential conjuncts using these variables. -/
abbrev Code := ℕ × RingFormulaCodes.Code × List Clause

private def asMatrix {α : Type} (m : MatrixFormula α) : EFormula α := ⟨0,m.rename Sum.inl⟩

@[simp] private theorem asMatrix_iff {R α : Type} [CommRing R] (m : MatrixFormula α) (v : α → R) :
    (asMatrix m).Realize v ↔ m.Realize v := by simp [asMatrix,EFormula.Realize,Function.comp_def]

private def clause (n w : ℕ) (b : Clause) : EFormula (Fin n ⊕ Fin w) :=
  (RingFormulaCodes.decode b.1.length b.2).call fun i => RingFormulaCodes.variableTerm n w (b.1.get i)

private def all {α : Type} (l : List (EFormula α)) : EFormula α :=
  l.foldr EFormula.conj (EFormula.atom 0 0)

@[simp] private theorem all_iff {R α : Type} [CommRing R] (l : List (EFormula α)) (v : α → R) :
    (all l).Realize v ↔ ∀ f∈l, f.Realize v := by
  induction l with
  | nil => simp [all]
  | cons a l ih => change (a.conj (all l)).Realize v ↔ _; simp [ih]

/-- Read a system as a closed formula of the ordinary ring language. -/
def decode (s : Code) : EFormula (Fin 0) :=
  let n := s.1
  let a := s.2.1
  let b := asMatrix (RingFormulaCodes.decode n a).matrix
  let f := (b.conj (all (s.2.2.map (clause n a.1)))).quantify
  (f.call (fun i => X (Sum.inr i))).quantify

def Truth (R : Type) [CommRing R] (s : Code) : Prop := (decode s).Realize (Fin.elim0 : Fin 0 → R)

private def arguments {R : Type} [CommRing R] {n w : ℕ} (v : Fin n → R) (z : Fin w → R)
    (l : List ℕ) (i : Fin l.length) : R :=
  eval₂Hom (Int.castRingHom R) (Sum.elim v z) (RingFormulaCodes.variableTerm n w (l.get i))

theorem truth_iff {R : Type} [CommRing R] (n : ℕ) (a : RingFormulaCodes.Code) (l : List Clause) :
    Truth R (n,a,l) ↔ ∃ v : Fin n → R, ∃ z : Fin a.1 → R,
      (RingFormulaCodes.decode n a).matrix.Realize (Sum.elim v z) ∧
      ∀ b ∈ l, (RingFormulaCodes.decode b.1.length b.2).Realize (arguments v z b.1) := by
  simp only [Truth,decode,EFormula.realize_quantify,EFormula.realize_call,eval₂Hom_X',Sum.elim_inr,
    EFormula.realize_conj,asMatrix_iff,all_iff]
  apply exists_congr
  intro v
  apply exists_congr
  intro z
  apply and_congr Iff.rfl
  constructor
  · intro h b hb
    have hh := h (clause n a.1 b) (List.mem_map.mpr ⟨b,hb,rfl⟩)
    exact (EFormula.realize_call ..).mp hh
  · intro h f hf
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hf
    exact (EFormula.realize_call ..).mpr (h b hb)

/-- A single arbitrary sentence is already a system, so this coding includes
every pure existential ring sentence. -/
theorem represents (ψ : EFormula (Fin 0)) :
    ∃ s : Code, ∀ (R : Type) [CommRing R], Truth R s ↔ ψ.Realize (Fin.elim0 : Fin 0 → R) := by
  obtain ⟨a,ha⟩ := RingFormulaCodes.represent ψ
  refine ⟨(0,a,[]),fun R _ => ?_⟩
  rw [truth_iff,← ha]
  exact ⟨fun ⟨v,z,hm,_⟩ => ⟨z,Subsingleton.elim v (Fin.elim0 : Fin 0 → R) ▸ hm⟩,
    fun ⟨z,hz⟩ => ⟨Fin.elim0,z,hz,by simp⟩⟩

private def guard (f : RingFormulaCodes.Code) (j : ℕ) : Clause := ([j+1,0],f)

/-- Existentially choose the generator, require its nonconstancy, and
relativize all of the original existentially quantified variables. -/
def relativize (f nonconst : RingFormulaCodes.Code) (a : RingFormulaCodes.Code) : Code :=
  (1,a,([0],nonconst) :: (List.range a.1).map (guard f))

theorem relativize_prim (f nonconst : RingFormulaCodes.Code) : Primrec (relativize f nonconst) := by
  have hg : Primrec (guard f) :=
    (Primrec.list_cons.comp Primrec.succ (Primrec.const [0])).pair (Primrec.const f)
  exact (Primrec.const 1).pair (Primrec.id.pair (Primrec.list_cons.comp (Primrec.const ([0],nonconst))
    (Primrec.list_map (Primrec.list_range.comp Primrec.fst) (hg.comp Primrec.snd).to₂)))

private theorem parameter_args {R : Type} [CommRing R] {w : ℕ} (v : Fin 1 → R) (z : Fin w → R) :
    arguments v z [0] = fun _ => v 0 := by
  funext i
  fin_cases i
  simp [arguments,RingFormulaCodes.variableTerm]

private theorem witness_args {R : Type} [CommRing R] {w : ℕ} (v : Fin 1 → R) (z : Fin w → R)
    (j : Fin w) : arguments v z [j.val+1,0] = ![z j,v 0] := by
  funext i
  fin_cases i <;> simp [arguments,RingFormulaCodes.variableTerm,j.isLt]

theorem relativize_correct {R : Type} [CommRing R] (q : ℕ) (φ : BinaryFormula)
    (f nonconst a : RingFormulaCodes.Code) (hf : RingFormulaCodes.decode 2 f = φ)
    (hn : RingFormulaCodes.decode 1 nonconst = EFormula.neAtom ((X 0 : Term (Fin 1))^q) (X 0)) :
    Truth R (relativize f nonconst a) ↔ (unnamed q φ (RingFormulaCodes.decode 1 a)).Realize
      (Fin.elim0 : Fin 0 → R) := by
  rw [relativize,truth_iff,unnamed_iff]
  constructor
  · rintro ⟨v,z,hm,hs⟩
    have hv := hs ([0],nonconst) (by simp)
    change (RingFormulaCodes.decode 1 nonconst).Realize (arguments v z [0]) at hv
    rw [hn,parameter_args] at hv
    refine ⟨v 0,by simpa using hv,(named_iff ..).mpr ⟨z,fun j => ?_,?_⟩⟩
    · have hj := hs (guard f j) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,List.mem_range.mpr j.isLt,rfl⟩))
      change (RingFormulaCodes.decode 2 f).Realize (arguments v z [j.val+1,0]) at hj
      rw [hf,witness_args v z j] at hj
      exact hj
    · have hv' : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
      rwa [← hv']
  · rintro ⟨u,hu,hnamed⟩
    obtain ⟨z,hz,hm⟩ := (named_iff ..).mp hnamed
    refine ⟨fun _ => u,z,hm,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · change (RingFormulaCodes.decode 1 nonconst).Realize (arguments (fun _ => u) z [0])
      rw [hn,parameter_args]
      simpa using hu
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
      let i : Fin a.1 := ⟨j,List.mem_range.mp hj⟩
      change (RingFormulaCodes.decode 2 f).Realize (arguments (fun _ => u) z [i.val+1,0])
      rw [hf,witness_args (fun _ => u) z i]
      exact hz i

end SentenceSystem

/-- The existential theory of the polynomial ring with its indeterminate
named many-one reduces to the pure existential theory of the rational function
field. The input and output each code genuine finite ring sentences. -/
theorem polynomial_theory_manyOne {p : ℕ} {φ : BinaryFormula} (h : DefinesPolyRing p φ)
    (k : Type) [Field k] [Finite k] [CharP k p] :
    (fun a : RingFormulaCodes.Code => (RingFormulaCodes.decode 1 a).Realize
      (fun _ => Polynomial.X : Fin 1 → Polynomial k)) ≤₀ SentenceSystem.Truth (RatFunc k) := by
  let := Fintype.ofFinite k
  let q := Fintype.card k
  obtain ⟨f,hf⟩ := RingFormulaCodes.represent φ
  obtain ⟨r,hr⟩ := RingFormulaCodes.represent (EFormula.neAtom ((X 0 : Term (Fin 1))^q) (X 0))
  exact ⟨SentenceSystem.relativize f r,(SentenceSystem.relativize_prim f r).to_comp,fun a =>
    (finite_field_reduction h k (RingFormulaCodes.decode 1 a)).symm.trans
      (SentenceSystem.relativize_correct q φ f r a hf hr).symm⟩

/-- The same reduction on ordinary natural-number Gödel codes. -/
theorem polynomial_theory_godel {p : ℕ} {φ : BinaryFormula} (h : DefinesPolyRing p φ)
    (k : Type) [Field k] [Finite k] [CharP k p] :
    toNat {a : RingFormulaCodes.Code | (RingFormulaCodes.decode 1 a).Realize
      (fun _ => Polynomial.X : Fin 1 → Polynomial k)} ≤₀
      toNat {s : SentenceSystem.Code | SentenceSystem.Truth (RatFunc k) s} :=
  manyOneReducible_toNat_toNat.mpr (polynomial_theory_manyOne h k)

end
end Fpt.Relativization
