import Fpt.Section02.Arithmetic
import Fpt.References.RingFormulaCodes

/-! Definition 2.17 on Gödel codes. Both languages use finite postfix
programs. The two ring predicates are supplied as sparse-polynomial formula
codes. The stack instructions for copying a term implement the two calls
in the translation of p-divisibility. -/
namespace Fpt.Arithmetic.TranslationCodes
open MvPolynomial PPV
noncomputable section

abbrev InputOp := ℕ ⊕ Fin 7
abbrev Input := ℕ × List InputOp
abbrev RingOp := ℕ ⊕ (ℕ ⊕ Fin 12)
abbrev Word := List RingOp
abbrev Output := RingFormulaCodes.Code × RingFormulaCodes.Code × ℕ × Word
abbrev Stack (α : Type) := List (Term α) × List (EFormula α)

private def instr (i : Fin 12) : RingOp := .inr (.inr i)
private def power (n : ℕ) : RingOp := .inr (.inl n)

private def termWord {α : Type} (index : α → ℕ) : AddTerm α → List InputOp
  | .var i => [.inl (index i)]
  | .zero => [.inr 0]
  | .one => [.inr 1]
  | .add a b => termWord index a ++ termWord index b ++ [.inr 2]

private def matrixWord {α : Type} (idx : α → ℕ) : PositiveMatrix α → List InputOp
  | .eqn a b => termWord idx a ++ termWord idx b ++ [.inr 3]
  | .pdiv a b => termWord idx a ++ termWord idx b ++ [.inr 4]
  | .conj a b => matrixWord idx a ++ matrixWord idx b ++ [.inr 5]
  | .disj a b => matrixWord idx a ++ matrixWord idx b ++ [.inr 6]

def encode {n : ℕ} (θ : PositiveFormula (Fin n)) : Input :=
  (θ.witnesses,matrixWord RingFormulaCodes.index θ.matrix)

private def inputVar (n w : ℕ) (i : ℕ) : AddTerm (Fin n ⊕ Fin w) :=
  if h : i<n then .var (.inl ⟨i,h⟩)
  else if h' : i-n<w then .var (.inr ⟨i-n,h'⟩) else .zero

private theorem inputVar_index {n w : ℕ} (i : Fin n ⊕ Fin w) :
    inputVar n w (RingFormulaCodes.index i) = .var i := by
  cases i with
  | inl i => simp [inputVar,RingFormulaCodes.index,i.isLt]
  | inr i => simp [inputVar,RingFormulaCodes.index,i.isLt,Nat.not_lt.mpr (Nat.le_add_right n i.val)]

private abbrev ArithmeticStack (α : Type) := List (AddTerm α) × List (PositiveMatrix α)
private def arithmeticTrue {α : Type} : PositiveMatrix α := .eqn .zero .zero

private def inputStep {α : Type} (v : ℕ → AddTerm α) (s : ArithmeticStack α) : InputOp → ArithmeticStack α
  | .inl i => (v i::s.1,s.2)
  | .inr op =>
    let b := s.1.headD .zero
    let a := s.1.tail.headD .zero
    let g := s.2.headD arithmeticTrue
    let f := s.2.tail.headD arithmeticTrue
    match op.val with
    | 0 => (.zero::s.1,s.2)
    | 1 => (.one::s.1,s.2)
    | 2 => (.add a b::s.1.tail.tail,s.2)
    | 3 => (s.1.tail.tail,.eqn a b::s.2)
    | 4 => (s.1.tail.tail,.pdiv a b::s.2)
    | 5 => (s.1,.conj f g::s.2.tail.tail)
    | _ => (s.1,.disj f g::s.2.tail.tail)

def decodeInput (n : ℕ) (s : Input) : PositiveFormula (Fin n) :=
  ⟨s.1,((s.2.foldl (inputStep (inputVar n s.1)) ([],[])).2.headD arithmeticTrue)⟩

private theorem readTermWord {α : Type} (idx : α → ℕ) (v : ℕ → AddTerm α)
    (hi : ∀ i, v (idx i)=.var i) (a : AddTerm α) (s : ArithmeticStack α) :
    (termWord idx a).foldl (inputStep v) s = (a::s.1,s.2) := by
  induction a generalizing s with
  | var i => simp [termWord,inputStep,hi]
  | zero => rfl
  | one => rfl
  | add a b ha hb => simp only [termWord,List.foldl_append,ha,hb]; rfl

private theorem readMatrixWord {α : Type} (idx : α → ℕ) (v : ℕ → AddTerm α)
    (hi : ∀ i, v (idx i)=.var i) (a : PositiveMatrix α) (s : ArithmeticStack α) :
    (matrixWord idx a).foldl (inputStep v) s = (s.1,a::s.2) := by
  induction a generalizing s with
  | eqn a b => simp only [matrixWord,List.foldl_append,readTermWord idx v hi]; rfl
  | pdiv a b => simp only [matrixWord,List.foldl_append,readTermWord idx v hi]; rfl
  | conj a b ha hb => simp only [matrixWord,List.foldl_append,ha,hb]; rfl
  | disj a b ha hb => simp only [matrixWord,List.foldl_append,ha,hb]; rfl

@[simp] theorem decodeInput_encode {n : ℕ} (θ : PositiveFormula (Fin n)) : decodeInput n (encode θ)=θ := by
  cases θ with
  | mk w m => simp [decodeInput,encode,readMatrixWord _ _ inputVar_index]

private def keywords (Q : ℕ) : List Word :=
  [[instr 0],[instr 1,power Q,instr 1,instr 3],[instr 2],[instr 4],
   [instr 9,instr 9,instr 1,instr 5,instr 10,instr 1,instr 5,instr 8],[instr 7],[instr 8]]

private def expand (Q : ℕ) : InputOp → Word
  | .inl i => [.inl i]
  | .inr i => (keywords Q).getD i.val []

private def guard (i : ℕ) : Word := [.inl i,instr 1,instr 6]

private def guards (indices : List ℕ) : Word :=
  indices.flatMap guard ++ [instr 11] ++ indices.map (fun _ => instr 7)

/-- Assemble the finite conjunctions of domain guards and translate each
arithmetic instruction. The header contains the two actual ring formulas. -/
def translateCode (n Q : ℕ) (F N : RingFormulaCodes.Code) (s : Input) : Output :=
  (F,N,s.1,guards (List.range n) ++ guards ((List.range s.1).map (n+·)) ++
    [instr 7] ++ s.2.flatMap (expand Q) ++ [instr 7])

private def taut {α : Type} : EFormula α := EFormula.atom 0 0

/-- Ordinary ring and Boolean constructors, with simultaneous substitution
into a previously serialized ring formula. -/
private def step {α : Type} (F : EFormula (Fin 3)) (N : BinaryFormula)
    (u : Term α) (v : ℕ → Term α) (s : Stack α) : RingOp → Stack α
  | .inl i => (v i::s.1,s.2)
  | .inr (.inl n) => (s.1.headD 0 ^ n::s.1.tail,s.2)
  | .inr (.inr op) =>
    let b := s.1.headD 0
    let a := s.1.tail.headD 0
    let t := s.1.tail.tail.headD 0
    let g := s.2.headD taut
    let f := s.2.tail.headD taut
    match op.val with
    | 0 => (1::s.1,s.2)
    | 1 => (u::s.1,s.2)
    | 2 => (a*b::s.1.tail.tail,s.2)
    | 3 => ((a-b)::s.1.tail.tail,s.2)
    | 4 => (s.1.tail.tail,(EFormula.atom a b)::s.2)
    | 5 => (s.1.tail.tail.tail,(F.call ![t,a,b])::s.2)
    | 6 => (s.1.tail.tail,(N.call ![a,b])::s.2)
    | 7 => (s.1,(f.conj g)::s.2.tail.tail)
    | 8 => (s.1,(f.disj g)::s.2.tail.tail)
    | 9 => (a::s.1,s.2)
    | 10 => (a::b::s.1.tail.tail,s.2)
    | _ => (s.1,taut::s.2)

private def numericInput (n w : ℕ) (i : ℕ) : Term ((Fin n ⊕ Fin 1) ⊕ Fin w) :=
  MvPolynomial.bind₁ inputs (RingFormulaCodes.variableTerm n w i)

@[simp] private theorem numericInput_index {n w : ℕ} (i : Fin n ⊕ Fin w) :
    numericInput n w (RingFormulaCodes.index i) = inputs i := by simp [numericInput]

def decode (n : ℕ) (r : Output) : EFormula (Fin n ⊕ Fin 1) :=
  let w := r.2.2.1
  let b := r.2.2.2.foldl (step (RingFormulaCodes.decode 3 r.1)
    (RingFormulaCodes.decode 2 r.2.1) parameter (numericInput n w)) ([],[])
  (b.2.headD taut).quantify

section StackProof
variable {α β : Type} (F : EFormula (Fin 3)) (N : BinaryFormula)
    (Q : ℕ) (u : Term α) (v : ℕ → Term α)

private theorem runTerm (idx : β → ℕ) (a : AddTerm β) (s : Stack α) :
    ((termWord idx a).flatMap (expand Q)).foldl (step F N u v) s =
      (arithmeticTerm (u^Q-u) (v ∘ idx) a::s.1,s.2) := by
  induction a generalizing s with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | add a b ha hb =>
    simp only [termWord,List.flatMap_append,List.foldl_append,ha,hb]
    rfl

private theorem runMatrix (idx : β → ℕ) (a : PositiveMatrix β) (s : Stack α) :
    ((matrixWord idx a).flatMap (expand Q)).foldl (step F N u v) s =
      (s.1,arithmeticMatrix F u (u^Q-u) (v ∘ idx) a::s.2) := by
  induction a generalizing s with
  | eqn a b =>
    simp only [matrixWord,List.flatMap_append,List.foldl_append,runTerm]
    rfl
  | pdiv a b =>
    simp only [matrixWord,List.flatMap_append,List.foldl_append,runTerm]
    rfl
  | conj a b ha hb =>
    simp only [matrixWord,List.flatMap_append,List.foldl_append,ha,hb]
    rfl
  | disj a b ha hb =>
    simp only [matrixWord,List.flatMap_append,List.foldl_append,ha,hb]
    rfl

private theorem guards_cons (i : ℕ) (l : List ℕ) : guards (i::l) = guard i ++ guards l ++ [instr 7] := by
  simp [guards,List.append_assoc]
  exact (List.replicate_succ ..).symm.trans (List.replicate_succ' ..)

private theorem runGuards {d : ℕ} (indices : Fin d → ℕ) (s : Stack α) :
    (guards (List.ofFn indices)).foldl (step F N u v) s =
      (s.1,allFin d (fun j => N.call ![v (indices j),u])::s.2) := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [List.ofFn_succ,guards_cons]
    simp only [List.foldl_append,ih]
    rfl

end StackProof

/-- Decoding the output recovers the existing variable-input translator
as a syntactically equal existential ring formula. -/
theorem decode_translate {n Q : ℕ} (F : RingFormulaCodes.Code) (N : RingFormulaCodes.Code)
    (θ : PositiveFormula (Fin n)) :
    decode n (translateCode n Q F N (encode θ)) =
      translate Q (RingFormulaCodes.decode 3 F) (RingFormulaCodes.decode 2 N) θ := by
  unfold decode translateCode encode
  dsimp only
  have hvals (a : ℕ) : List.range a = List.ofFn (fun i : Fin a => i.val) := by
    apply List.ext_getElem <;> simp
  have hb : (List.range θ.witnesses).map (n+·) = List.ofFn (fun j : Fin θ.witnesses => n+j.val) := by
    rw [hvals]
    simp [List.map_ofFn,Function.comp_def]
  rw [hvals n,hb]
  simp only [List.foldl_append,runGuards,runMatrix]
  have hi : numericInput n θ.witnesses ∘ RingFormulaCodes.index = inputs := funext numericInput_index
  rw [hi]
  have hfree (i : Fin n) : numericInput n θ.witnesses i.val = inputs (.inl i) := numericInput_index (.inl i)
  have hbound (j : Fin θ.witnesses) : numericInput n θ.witnesses (n+j.val) = inputs (.inr j) := numericInput_index (.inr j)
  simp only [hfree,hbound]
  rfl

private theorem expand_prim (Q : ℕ) : Primrec (expand Q) := by
  have hvar : Primrec₂ (fun (_ : InputOp) (i : ℕ) => ([.inl i] : Word)) :=
    (Primrec.list_cons.comp (Primrec.sumInl.comp Primrec.snd) (Primrec.const [])).to₂
  have hop : Primrec₂ (fun (_ : InputOp) (i : Fin 7) => (keywords Q).getD i.val []) :=
    ((Primrec.list_getD []).comp (Primrec.const (keywords Q)) (Primrec.fin_val.comp Primrec.snd)).to₂
  exact (Primrec.sumCasesOn Primrec.id hvar hop).of_eq (fun s => by cases s <;> rfl)

private theorem guard_prim : Primrec guard :=
  Primrec.list_cons.comp Primrec.sumInl (Primrec.const [instr 1,instr 6])

private theorem guards_prim : Primrec guards := by
  apply Primrec.list_append.comp
  · exact Primrec.list_append.comp (Primrec.list_flatMap Primrec.id (guard_prim.comp Primrec.snd).to₂)
      (Primrec.const [instr 11])
  · exact Primrec.list_map Primrec.id (Primrec.const (instr 7)).to₂

private theorem assemble_prim {A : Type} [Primcodable A] {arity : A → ℕ} {source : A → Input}
    (Q : ℕ) (F N : RingFormulaCodes.Code) (ha : Primrec arity) (hs : Primrec source) :
    Primrec (fun x => translateCode (arity x) Q F N (source x)) := by
  apply (Primrec.const F).pair
  apply (Primrec.const N).pair
  apply (Primrec.fst.comp hs).pair
  have il : Primrec (fun x => (List.range (source x).1).map (arity x+·)) := Primrec.list_map
    (Primrec.list_range.comp (Primrec.fst.comp hs)) (Primrec.nat_add.comp (ha.comp Primrec.fst) Primrec.snd).to₂
  have g := Primrec.list_append.comp (guards_prim.comp (Primrec.list_range.comp ha)) (guards_prim.comp il)
  have f := Primrec.list_flatMap (Primrec.snd.comp hs) ((expand_prim Q).comp Primrec.snd).to₂
  exact Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp g (Primrec.const [instr 7])) f) (Primrec.const [instr 7])

/-- Effectiveness of Definition 2.17 for fixed defining formulas of the two
predicates. All substitutions and variable numbers are part of the output code. -/
theorem translateCode_prim (n Q : ℕ) (F N : RingFormulaCodes.Code) :
    Primrec (translateCode n Q F N) :=
  assemble_prim Q F N (Primrec.const n) Primrec.id

theorem exists_computable_translation {n : ℕ} (Q : ℕ) (F : EFormula (Fin 3)) (N : BinaryFormula) :
    ∃ t : Input → Output, Computable t ∧ ∀ θ : PositiveFormula (Fin n),
      decode n (t (encode θ)) = translate Q F N θ := by
  obtain ⟨f,hf⟩ := RingFormulaCodes.represent F
  obtain ⟨r,hr⟩ := RingFormulaCodes.represent N
  exact ⟨translateCode n Q f r,(translateCode_prim n Q f r).to_comp,
    fun θ => by simpa only [hf,hr] using decode_translate (Q := Q) f r θ⟩

/-- The same assertion with ordinary natural-number Gödel codes, including
decoding of the output to the existing formula over the ring language. -/
theorem exists_nat_translation {n : ℕ} (Q : ℕ) (F : EFormula (Fin 3)) (N : BinaryFormula) :
    ∃ t : ℕ → ℕ, Computable t ∧ ∀ θ : PositiveFormula (Fin n),
      ((Encodable.decode (α := Output) (t (Encodable.encode (encode θ)))).map (decode n)) =
        some (translate Q F N θ) := by
  obtain ⟨T,hT,hθ⟩ := exists_computable_translation (n := n) Q F N
  let f := fun j : ℕ => Encodable.encode (T ((Encodable.decode (α := Input) j).getD (0,[])))
  refine ⟨f,Computable.encode.comp (hT.comp (Computable.option_getD Computable.decode (Computable.const _))),?_⟩
  intro θ
  simp only [f,Encodable.encodek,Option.getD_some,Option.map_some,hθ]

/-- One computable transformation also handles variable arity. The input
and output Gödel numbers both record the arity of the arithmetic variables. -/
theorem uniform_nat_translation (Q : ℕ) (F : EFormula (Fin 3)) (N : BinaryFormula) :
    ∃ t : ℕ → ℕ, Computable t ∧ ∀ n (θ : PositiveFormula (Fin n)), ∃ f : Output,
      Encodable.decode (α := ℕ × Output) (t (Encodable.encode (n,encode θ))) = some (n,f) ∧
        decode n f = translate Q F N θ := by
  obtain ⟨f,hf⟩ := RingFormulaCodes.represent F
  obtain ⟨r,hr⟩ := RingFormulaCodes.represent N
  let T := fun v : ℕ × Input => (v.1,translateCode v.1 Q f r v.2)
  have hT : Primrec T := Primrec.fst.pair (assemble_prim Q f r Primrec.fst Primrec.snd)
  let t := fun j : ℕ => Encodable.encode (T ((Encodable.decode (α := ℕ × Input) j).getD (0,0,[])))
  refine ⟨t,Computable.encode.comp (hT.to_comp.comp (Computable.option_getD Computable.decode
    (Computable.const _))),fun n θ => ⟨translateCode n Q f r (encode θ),?_,?_⟩⟩
  · simp only [t,Encodable.encodek,Option.getD_some,T]
  · simpa only [hf,hr] using decode_translate (Q := Q) f r θ

end
end Fpt.Arithmetic.TranslationCodes
