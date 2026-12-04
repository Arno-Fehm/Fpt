import Fpt.Section02.ComputableCodes
import Fpt.References.PrincipalUnits
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Effective numerical relations in the coefficient tests. Computational
witnesses for polynomial divisibility are quotients in the sparse-list
presentation. -/

namespace Fpt.Encoding
open Polynomial
open PolynomialCodes
noncomputable section

variable {k A : Type} [Field k] [Finite k] [Primcodable k] [Primcodable A]

private def codePow (a : Code k) (n : ℕ) : Code k :=
  Nat.rec [(0,1)] (fun _ z => mul z a) n

private theorem codePow_prim : Primrec₂ (codePow (k := k)) :=
  Primrec.nat_rec (Primrec.const ([(0,1)] : Code k)) (show Primrec₂ (fun a (r : ℕ × Code k) => mul r.2 a) from
    mul_prim.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)

omit [Finite k] [Primcodable k] in
private theorem val_codePow (a : Code k) (n : ℕ) : val (codePow a n)=(val a)^n := by
  induction n with
  | zero => simp [codePow]
  | succ n ih => change val (mul (codePow a n) a)=_; simp [ih,pow_succ]

private def codeComp (f x : Code k) : Code k := f.flatMap (fun m =>
  mul [(0,m.2)] (codePow x m.1))

private theorem codeComp_prim : Primrec₂ (codeComp (k := k)) := by
  apply Primrec.list_flatMap Primrec.fst
  apply mul_prim.comp
  · exact Primrec.list_cons.comp ((Primrec.const 0).pair (Primrec.snd.comp Primrec.snd)) (Primrec.const [])
  · exact codePow_prim.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)

omit [Finite k] [Primcodable k] in
private theorem val_codeComp (f x : Code k) : val (codeComp f x)=(val f).comp (val x) := by
  induction f with
  | nil => simp [codeComp]
  | cons m f ih =>
    change val (mul [(0,m.2)] (codePow x m.1) ++ codeComp f x)=_
    simp [ih,val_codePow,← C_mul_X_pow_eq_monomial,add_comp,mul_comp,pow_comp]

/-- A polynomial-valued function with a primitive recursive function on
sparse codes. This is closed under symbolic composition and variable powers. -/
def Represented (f : A → Polynomial k) : Prop := ∃ e : A → Code k, Primrec e ∧ ∀ x, val (e x)=f x

namespace Represented
variable {f g : A → Polynomial k}
omit [Finite k] in
theorem const (c : Polynomial k) : Represented (fun _ : A => c) := by
  obtain ⟨a,ha⟩ := PolynomialCodes.onto c
  exact ⟨fun _ => a, Primrec.const _,fun _ => ha⟩

omit [Finite k] in
theorem of_code {e : A → Code k} (h : Primrec e) : Represented (fun a => val (e a)) :=
  ⟨e,h,fun _ => rfl⟩

omit [Finite k] in
theorem add (hf : Represented f) (hg : Represented g) : Represented (fun a => f a + g a) := by
  obtain ⟨s,hs,hs'⟩ := hf
  obtain ⟨t,ht,ht'⟩ := hg
  exact ⟨fun a => s a ++ t a,Primrec.list_append.comp hs ht,by simp [hs',ht']⟩

theorem mul (hf : Represented f) (hg : Represented g) : Represented (fun a => f a * g a) := by
  obtain ⟨s,hs,hs'⟩ := hf
  obtain ⟨t,ht,ht'⟩ := hg
  exact ⟨fun a => PolynomialCodes.mul (s a) (t a),mul_prim.comp hs ht,by simp [hs',ht']⟩

theorem sub (hf : Represented f) (hg : Represented g) : Represented (fun a => f a - g a) := by
  simpa [sub_eq_add_neg] using hf.add ((const (-1:Polynomial k)).mul hg)

theorem pow (hf : Represented f) {n : A → ℕ} (hn : Primrec n) : Represented (fun a => f a ^ n a) := by
  obtain ⟨s,hs,hs'⟩ := hf
  exact ⟨fun a => codePow (s a) (n a),codePow_prim.comp hs hn,fun a => by rw [val_codePow,hs']⟩

theorem comp (hf : Represented f) (hg : Represented g) : Represented (fun a => (f a).comp (g a)) := by
  obtain ⟨s,hs,hs'⟩ := hf
  obtain ⟨t,ht,ht'⟩ := hg
  exact ⟨fun a => codeComp (s a) (t a),codeComp_prim.comp hs ht,fun a => by rw [val_codeComp,hs',ht']⟩

theorem equal (hf : Represented f) (hg : Represented g) : PrimrecPred (fun a => f a = g a) := by
  obtain ⟨s,hs,hs'⟩ := hf
  obtain ⟨t,ht,ht'⟩ := hg
  exact (PolynomialCodes.equal_prim.comp hs ht).of_eq (fun a => by simp [hs',ht'])

omit [Finite k] in
theorem sum {D : ℕ} {t : Fin D → A → Polynomial k} (ht : ∀ j, Represented (t j)) :
    Represented (fun a => ∑ j, t j a) := by
  induction D with
  | zero => simpa using (const (0 : Polynomial k) : Represented (fun _ : A => (0 : Polynomial k)))
  | succ D ih => simpa [Fin.sum_univ_succ] using (ht 0).add (ih (fun j => ht j.succ))

end Represented

variable {p : ℕ} [hp : Fact p.Prime]

theorem degree_decode_prim [Primcodable (ZMod p)] : Primrec (fun n => (decode p n).natDegree) := by
  classical
  let test := fun n i : ℕ => PolynomialCodes.coeff (sparse p n) i ≠ 0
  have ht : PrimrecRel test := (Primrec.eq.comp (coeff_prim.comp (sparse_prim.comp Primrec.fst) Primrec.snd)
    (Primrec.const (0 : ZMod p))).not
  apply (Primrec.nat_findGreatest Primrec.id ht).of_eq
  intro n
  have hcoef (i : ℕ) : test n i ↔ (decode p n).coeff i ≠ 0 := by
    change PolynomialCodes.coeff (sparse p n) i ≠ 0 ↔ _
    rw [← val_coeff,sparse_val]
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨?_,?_,?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    change n < i at hi
    rw [decode_coeff,Nat.div_eq_of_lt (hi.trans (Nat.lt_pow_self hp.out.one_lt))]
    simp
  · intro hpos
    apply (hcoef _).mpr
    have hn : decode p n ≠ 0 := fun h => hpos (by simp [h])
    exact leadingCoeff_ne_zero.mpr hn
  · intro i hi _
    simp [hcoef, coeff_eq_zero_of_natDegree_lt hi]

def PackingRelation (p Q : ℕ) (v : Fin 7 → ℕ) : Prop :=
  let f := decode p (v 0)
  let fStar := decode p (v 1)
  let N := v 2
  let M := v 3
  let β := v 4
  let Cx := v 5
  let Cw := v 6
  let L := Pasten.lambda p
  (¬p ∣ M) ∧ 0<M ∧ 0<β ∧
    (X^M-1 ∣ (1+X)^N-fStar) ∧ (X^(2*β) ∣ fStar-(1+X^β*f.comp (X^L))) ∧
    Cx+Q*L*f.natDegree < β*(Q-4) ∧ Cw+Q*fStar.natDegree < Q*(M-4)

private def sparseDegreeBound (a : Code k) : ℕ := a.foldr (fun m t => m.1+t) 0

omit [Finite k] [Field k] in
private theorem sparseDegreeBound_prim : Primrec (sparseDegreeBound (k := k)) :=
  Primrec.list_foldr (h := fun (_ : Code k) (m : (ℕ × k) × ℕ) => m.1.1+m.2)
    Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd))

omit [Finite k] [Primcodable k] in
private theorem degree_le_sparseDegreeBound (a : Code k) : (val a).natDegree ≤ sparseDegreeBound a := by
  induction a with
  | nil => simp [sparseDegreeBound]
  | cons m l ih =>
    apply (natDegree_add_le ..).trans
    exact max_le (Nat.le_add_right .. |>.trans' (natDegree_monomial_le m.2))
      (ih.trans (Nat.le_add_left ..))

private theorem code_lt_degree_pow (f : Polynomial (ZMod p)) : code f < p^(f.natDegree+1) := by
  have h := Nat.lt_base_pow_length_digits (m := code f) hp.out.one_lt
  rw [digits_code] at h
  by_cases hz : f=0
  · subst f
    simp [code,digits,hp.out.pos]
  · simpa [digits,hz] using h

/-- Divisibility is primitive recursive: every nonzero numerator that is
divisible has a quotient of degree at most its own degree. Its base-p
index is therefore accessible through a bounded search. -/
theorem Represented.dvd {f g : A → Polynomial (ZMod p)} [Primcodable (ZMod p)]
    (hf : Represented f) (hg : Represented g) : PrimrecPred (fun a => f a ∣ g a) := by
  obtain ⟨s,hs,he⟩ := hf
  obtain ⟨t,ht,he'⟩ := hg
  let b := fun a => p^(sparseDegreeBound (t a)+1)
  have hb : Primrec b := (power_prim p).comp
    (Primrec.succ.comp (sparseDegreeBound_prim.comp ht))
  have eq : PrimrecRel (fun (n : ℕ) (a : A) => g a=f a*decode p n) := by
    have g' : Represented (fun z : ℕ × A => g z.2) :=
      ⟨_,ht.comp Primrec.snd,fun z => he' z.2⟩
    have f' : Represented (fun z : ℕ × A => f z.2) :=
      ⟨_,hs.comp Primrec.snd,fun z => he z.2⟩
    have q : Represented (fun z : ℕ × A => decode p z.1) :=
      ⟨_,sparse_prim.comp Primrec.fst,fun z => sparse_val z.1⟩
    exact g'.equal (f'.mul q)
  apply (eq.exists_mem_list.comp (Primrec.list_range.comp hb) Primrec.id).of_eq
  intro a
  constructor
  · rintro ⟨n,_,hn⟩
    exact ⟨decode p n,hn⟩
  · rintro ⟨q,hq⟩
    by_cases hg₀ : g a=0
    · have hpos : 0<b a := pow_pos hp.out.pos _
      exact ⟨code (0 : Polynomial (ZMod p)),List.mem_range.mpr (by simpa [code,digits] using hpos),
        by simp only [id_eq,decode_code,hg₀,mul_zero]⟩
    have hn : f a≠0 ∧ q≠0 := mul_ne_zero_iff.mp (hq ▸ hg₀)
    have hdeg : q.natDegree ≤ sparseDegreeBound (t a) := by
      apply le_trans _ (degree_le_sparseDegreeBound _)
      rw [he',hq,natDegree_mul hn.1 hn.2]
      omega
    exact ⟨code q,List.mem_range.mpr ((code_lt_degree_pow q).trans_le
      (Nat.pow_le_pow_right hp.out.pos (Nat.succ_le_succ hdeg))),by rwa [decode_code]⟩

theorem packing_prim (Q : ℕ) [Primcodable (ZMod p)] : PrimrecPred (PackingRelation p Q) := by
  let A := Fin 7 → ℕ
  let arg := fun (i : Fin 7) (a : A) => a i
  have harg (i : Fin 7) : Primrec (arg i) := Primrec.fin_app.comp Primrec.id (Primrec.const i)
  have polynomial (i : Fin 7) : Represented (fun a => decode p (arg i a)) :=
    ⟨fun a => sparse p (arg i a), sparse_prim.comp (harg i), fun _ => sparse_val _⟩
  let L := Pasten.lambda p
  have hX : Represented (fun _ : A => (X : Polynomial (ZMod p))) := Represented.const _
  have h1 : Represented (fun _ : A => (1 : Polynomial (ZMod p))) := Represented.const _
  have h₂ := Primrec.nat_mul.comp (Primrec.const 2) (harg 4)
  have t := ((h1.add hX).pow (harg 2)).sub (polynomial 1)
  have z := (polynomial 1).sub (h1.add ((hX.pow (harg 4)).mul
    ((polynomial 0).comp (hX.pow (Primrec.const L)))))
  have div1 := ((hX.pow (harg 3)).sub h1).dvd t
  have div2 := (hX.pow h₂).dvd z
  have cop : PrimrecPred (fun a => ¬ p ∣ arg 3 a) :=
    ((Primrec.eq.comp (Primrec.nat_mod.comp (harg 3) (Primrec.const p)) (Primrec.const 0)).not).of_eq
      (fun a => not_congr Nat.dvd_iff_mod_eq_zero.symm)
  have pos1 := Primrec.nat_lt.comp (Primrec.const 0) (harg 3)
  have pos2 := Primrec.nat_lt.comp (Primrec.const 0) (harg 4)
  have size1 := Primrec.nat_lt.comp
    (Primrec.nat_add.comp (harg 5) (Primrec.nat_mul.comp (Primrec.const (Q*L)) ((degree_decode_prim (p := p)).comp (harg 0))))
    (Primrec.nat_mul.comp (harg 4) (Primrec.const (Q-4)))
  have size2 := Primrec.nat_lt.comp
    (Primrec.nat_add.comp (harg 6) (Primrec.nat_mul.comp (Primrec.const Q) ((degree_decode_prim (p := p)).comp (harg 1))))
    (Primrec.nat_mul.comp (Primrec.const Q) (Primrec.nat_sub.comp (harg 3) (Primrec.const 4)))
  exact cop.and (pos1.and (pos2.and (div1.and (div2.and (size1.and size2)))))

theorem packing_re (Q : ℕ) [Primcodable (ZMod p)] : REPred (PackingRelation p Q) :=
  (packing_prim Q).computablePred.to_re

def basisParameter (p Q : ℕ) : Polynomial (ZMod p) := (X^Q-X)^(Pasten.lambda p)

def DecompositionRelation (p Q : ℕ) (v : Fin (Q*Pasten.lambda p+1) → ℕ) : Prop :=
  decode p (v 0) = ∑ j : Fin (Q*Pasten.lambda p), X^(j:ℕ)*(decode p (v j.succ)).comp (basisParameter p Q)

theorem decomposition_prim (Q : ℕ) [Primcodable (ZMod p)] : PrimrecPred (DecompositionRelation p Q) := by
  let A := Fin (Q*Pasten.lambda p+1) → ℕ
  have poly (i : Fin (Q*Pasten.lambda p+1)) : Represented (fun a : A => decode p (a i)) :=
    ⟨fun a => sparse p (a i),sparse_prim.comp (Primrec.fin_app.comp Primrec.id (Primrec.const i)),
      fun _ => sparse_val _⟩
  exact (poly 0).equal (Represented.sum (fun j => (Represented.const (X^(j:ℕ))).mul
    ((poly j.succ).comp (Represented.const (basisParameter p Q)))))

end
end Fpt.Encoding
