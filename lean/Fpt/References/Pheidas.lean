import Fpt.References.PPVFormulas
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Zify
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin

/-! Multiplication in the additive language with symmetric divisibility by
powers of a fixed (p>1), following Pheidas (1987), as used in
Pasten–Pheidas–Vidaux (2014), Theorem 4.3(1). -/

namespace Fpt.PPV
local infixr:40 " ⋏ " => PositiveFormula.conj
local infixl:65 " ⊞ " => AddTerm.add

/-- Multiplying by an unknown power of (p) needs only two supplementary
power variables (P,T). Their gaps distinguish the directed exponents. -/
def shiftFormula : PositiveFormula (Fin 3) :=
  let x : AddTerm (Fin 3 ⊕ Fin 2) := .var (.inl 0)
  let y : AddTerm (Fin 3 ⊕ Fin 2) := .var (.inl 1)
  let z : AddTerm (Fin 3 ⊕ Fin 2) := .var (.inl 2)
  let P : AddTerm (Fin 3 ⊕ Fin 2) := .var (.inr 0)
  let T : AddTerm (Fin 3 ⊕ Fin 2) := .var (.inr 1)
  (pPower y ⋏ pPower P ⋏ pPower T ⋏ leFormula (x⊞.one) P ⋏
   leFormula (y⊞.one) P ⋏ leFormula (z⊞.one) P ⋏ leFormula P T ⋏
   multiple (P⊞.one) (T⊞y) ⋏ multiple (P⊞x) (T⊞z)).quantify

def ShiftTest (p x y z : ℕ) : Prop := ∃ P T : ℕ, (∃ j : ℕ, y=p^j) ∧
  (∃ s : ℕ, P=p^s) ∧ (∃ t : ℕ, T=p^t) ∧ x<P ∧ y<P ∧ z<P ∧ P≤T ∧
  (∃ k : ℕ, T+y=(P+1)*p^k) ∧ ∃ l : ℕ, T+z=(P+x)*p^l

theorem realize_shift_test {p : ℕ} (hp : 1 < p) (x y z : ℕ) :
    shiftFormula.Realize p ![x,y,z] ↔ ShiftTest p x y z := by
  unfold shiftFormula ShiftTest
  rw [PositiveFormula.realize_quantify, Fin.exists_fin_succ_pi]
  simp only [Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, PositiveFormula.realize_conj,
    realize_pPower, realize_le, realize_multiple _ _ (by omega : 0<p), AddTerm.eval]
  rfl

private theorem power_gap {p i j : ℕ} (hp : 1 < p) (hlt : i < j) : 2*p^i ≤ p^j := by
  calc
    _ ≤ p*p^i := Nat.mul_le_mul_right _ hp
    _ = p^(i+1) := (pow_succ' ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hlt

theorem shift_test_iff {p : ℕ} (hp : 1<p) (x y z : ℕ) :
    ShiftTest p x y z ↔ (∃ j : ℕ, y=p^j) ∧ z=x*y := by
  constructor
  · rintro ⟨P,T,⟨j,rfl⟩,⟨s,rfl⟩,⟨t,rfl⟩,hx,hy,hz,hst,⟨k,hk⟩,⟨l,hl⟩⟩
    have h₀ : 0<p := by omega
    have hst' : s ≤ t := (pow_right_strictMono₀ hp).le_iff_le.mp hst
    have hkmod : p^j = p^k % p^s := by
      have he := congrArg (fun n => n % p^s) hk
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow _ hst'),
        Nat.mod_eq_of_lt hy, Nat.zero_add, Nat.mod_eq_of_lt hy, Nat.add_mul,one_mul,
        Nat.mul_add_mod] at he
      exact he
    have hks : k<s := by
      by_contra! hks
      rw [Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow _ hks)] at hkmod
      exact (pow_ne_zero j h₀.ne') hkmod
    rw [Nat.mod_eq_of_lt (pow_lt_pow_right₀ hp hks)] at hkmod
    rw [← hkmod, Nat.add_mul, one_mul] at hk
    have hT : p^t = p^s*p^j := Nat.add_right_cancel hk
    rw [hT] at hl
    have hlj : l = j := by
      rcases lt_trichotomy l j with h|h|h
      · have h₁ := Nat.mul_lt_mul_of_pos_right (show p^s+x<2*p^s by omega) (pow_pos h₀ l)
        have h₂ := Nat.mul_le_mul_left (p^s) (power_gap hp h)
        nlinarith only [hl,h₁,h₂]
      · exact h
      · have h₁ := Nat.mul_le_mul_left (p^s) (power_gap hp h)
        have h₂ := Nat.le_mul_of_pos_right (p^s) (pow_pos h₀ j)
        have h₃ := Nat.mul_le_mul_right (p^l) (show p^s ≤ p^s+x by omega)
        nlinarith only [hl,h₁,h₂,h₃,hz]
    rw [hlj, Nat.add_mul] at hl
    exact ⟨⟨j,rfl⟩, Nat.add_left_cancel hl⟩
  · rintro ⟨⟨j,rfl⟩,rfl⟩
    let s := x+p^j+x*p^j+1
    have hs : s < p^s := Nat.lt_pow_self hp
    have hx : x < p^s := by dsimp [s] at hs ⊢; omega
    have hy : p^j < p^s := by dsimp [s] at hs ⊢; omega
    have hz : x*p^j < p^s := by dsimp [s] at hs ⊢; omega
    refine ⟨p^s,p^s*p^j,⟨j,rfl⟩,⟨s,rfl⟩,⟨s+j,(pow_add ..).symm⟩,hx,hy,hz,
      Nat.le_mul_of_pos_right _ (pow_pos (by omega) j),⟨j,?_⟩,⟨j,?_⟩⟩ <;> ring

theorem realize_shift {p : ℕ} (hp : 1 < p) (x y z : ℕ) :
    shiftFormula.Realize p ![x,y,z] ↔ (∃ j : ℕ, y=p^j) ∧ z=x*y :=
  (realize_shift_test hp ..).trans (shift_test_iff hp ..)

private theorem shift_call {α : Type} (a b c : AddTerm α) {p : ℕ} (hp : 1<p) (v : α → ℕ) :
    (shiftFormula.call ![a,b,c]).Realize p v ↔
      (∃ j : ℕ, b.eval v=p^j) ∧ c.eval v=a.eval v*b.eval v := by
  rw [PositiveFormula.realize_call]
  have he : (fun i => (![a,b,c] i).eval v) = ![a.eval v,b.eval v,c.eval v] := by
    funext i
    fin_cases i <;> rfl
  rw [he,realize_shift hp]

/-- Square (m=n^2) by reduction modulo (A-1). Every multiplication in
the displayed formula uses a multiplier already constrained to be a power. -/
def squareFormula : PositiveFormula (Fin 2) :=
  let x : AddTerm (Fin 2 ⊕ Fin 13) := .var (.inl 0)
  let y : AddTerm (Fin 2 ⊕ Fin 13) := .var (.inl 1)
  let w := fun i : Fin 13 => (AddTerm.var (.inr i) : AddTerm (Fin 2 ⊕ Fin 13))
  let B := w 0
  let A := w 1
  let C := w 2
  let H := w 3
  let K := w 4
  let d := w 5
  let e := w 6
  let AH := w 7
  let AK := w 8
  let AAK := w 9
  let CC := w 10
  let Ad := w 11
  let Ae := w 12
  let sh := fun a b c => shiftFormula.call ![a,b,c]
  let eq := fun s t => PositiveFormula.atom (.eqn s t)
  (sh B B A ⋏ sh C C CC ⋏ sh H A AH ⋏ sh K A AK ⋏ sh AK A AAK ⋏
   sh d A Ad ⋏ sh e A Ae ⋏ leFormula ((x⊞.one)⊞.one) B ⋏
   leFormula ((y⊞.one)⊞.one) A ⋏ eq (AH⊞.one) (H⊞C) ⋏
   eq ((AAK⊞K)⊞(C⊞C)) (((AK⊞AK)⊞CC)⊞.one) ⋏
   eq (Ad⊞x) (H⊞d) ⋏ eq (Ae⊞y) (K⊞e)).quantify

def SquareTest (p x y : ℕ) : Prop := ∃ B A C H K d e : ℕ,
  (∃ j : ℕ, B=p^j) ∧ (∃ j : ℕ, C=p^j) ∧ A=B*B ∧ x+2≤B ∧ y+2≤A ∧
  H*A+1=H+C ∧ K*A*A+K+(C+C)=K*A+K*A+C*C+1 ∧ d*A+x=H+d ∧ e*A+y=K+e

theorem realize_square_test {p : ℕ} (hp : 1<p) (x y : ℕ) :
    squareFormula.Realize p ![x,y] ↔ SquareTest p x y := by
  unfold squareFormula
  rw [PositiveFormula.realize_quantify]
  simp only [PositiveFormula.realize_conj,shift_call _ _ _ hp,realize_le,
    PositiveFormula.realize_atom,PositiveMatrix.Realize,AddTerm.eval,Sum.elim_inr,Sum.elim_inl,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨w,⟨hB,hA⟩,⟨hC,hCC⟩,⟨_,hAH⟩,⟨_,hAK⟩,⟨_,hAAK⟩,⟨_,hAd⟩,⟨_,hAe⟩,
      hx,hy,hh,hk,hd,he⟩
    refine ⟨w 0,w 1,w 2,w 3,w 4,w 5,w 6,hB,hC,hA,hx,hy,?_⟩
    simp only [hAH,hAAK,hAK,hCC,hAd,hAe] at hh hk hd he
    exact ⟨hh,hk,hd,he⟩
  · rintro ⟨B,A,C,H,K,d,e,⟨b,hB⟩,hC,rfl,hx,hy,hh,hk,hd,he⟩
    let A := B*B
    have hA : ∃ j : ℕ, A=p^j := ⟨b+b,by simp [A,hB,pow_add]⟩
    refine ⟨![B,A,C,H,K,d,e,H*A,K*A,K*A*A,C*C,d*A,e*A],?_⟩
    exact ⟨⟨⟨b,hB⟩,rfl⟩,⟨hC,rfl⟩,⟨hA,rfl⟩,⟨hA,rfl⟩,⟨hA,rfl⟩,⟨hA,rfl⟩,⟨hA,rfl⟩,
      hx,hy,hh,hk,hd,he⟩

private theorem force_square {A C H K : ℕ} (hA : 1 < A) (hh : H*A+1=H+C)
    (hk : K*A*A+K+(C+C)=K*A+K*A+C*C+1) : K=H^2 := by
  have hh' : (H:ℤ)*A+1=H+C := by exact_mod_cast hh
  have hk' : (K:ℤ)*A*A+K+(C+C)=K*A+K*A+C*C+1 := by exact_mod_cast hk
  have he : ((A:ℤ)-1)^2*((K:ℤ)-H^2) = 0 := by
    linear_combination hk' - (((A:ℤ)-1)*H+(C-1))*hh'
  have hne : (A:ℤ)-1 ≠ 0 := by omega
  have h := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hne))
  exact_mod_cast h

private theorem geo_witness (A n : ℕ) : ∃ H d : ℕ, H*A+1=H+A^n ∧ d*A+n=H+d := by
  induction n with
  | zero => exact ⟨0,0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨H,d,hH,hd⟩ := ih
    refine ⟨H+A^n,d+H,?_,?_⟩ <;> (try rw [pow_succ]) <;> nlinarith only [hH,hd]

theorem square_test_iff {p : ℕ} (hp : 1<p) (x y : ℕ) : SquareTest p x y ↔ y=x^2 := by
  constructor
  · rintro ⟨B,A,C,H,K,d,e,_,_,hA,hx,hy,hh,hk,hd,he⟩
    have hai : 1<A := by omega
    have hk' := force_square hai hh hk
    have modA {q z r : ℕ} (hr : q*A+z=r+q) : z ≡ r [MOD A-1] := by
      apply Nat.modEq_iff_dvd.mpr
      refine ⟨(q:ℤ),?_⟩
      rw [Nat.cast_sub (by omega : 1≤A),Nat.cast_one]
      have hr' : (q:ℤ)*A+z=r+q := by exact_mod_cast hr
      linarith only [hr',mul_comm (q:ℤ) A]
    have hxy : y ≡ x^2 [MOD A-1] := (modA he).trans (hk' ▸ (modA hd).pow 2).symm
    apply hxy.eq_of_lt_of_lt (by omega)
    have hxx := Nat.mul_le_mul hx hx
    rw [hA]
    have hlt : x^2+1<B*B := by nlinarith only [hxx]
    omega
  · rintro rfl
    let b := x+2
    let B := p^b
    let A := B*B
    have hx : x+2≤B := le_of_lt (Nat.lt_pow_self hp : b < B)
    have hy : x^2+2≤A := by
      have hxx := Nat.mul_le_mul hx hx
      dsimp [A]
      nlinarith only [hxx]
    obtain ⟨H,d,hh,hd⟩ := geo_witness A x
    refine ⟨B,A,A^x,H,H^2,d,d*(H+x),⟨b,rfl⟩,⟨(b+b)*x,by simp [A,B,pow_add,pow_mul]⟩,
      rfl,hx,hy,hh,?_,hd,?_⟩
    · have he : ((H:ℤ)*A+1) = H + (A:ℤ)^x := by exact_mod_cast hh
      zify
      linear_combination ((H*(A-1):ℤ) + ((A:ℤ)^x-1))*he
    · have he : (d:ℤ)*A+x=H+d := by exact_mod_cast hd
      zify
      linear_combination ((H:ℤ)+x)*he

theorem realize_square {p : ℕ} (hp : 1<p) (x y : ℕ) :
    squareFormula.Realize p ![x,y] ↔ y=x^2 :=
  (realize_square_test hp ..).trans (square_test_iff hp ..)

def multiplication : PositiveFormula (Fin 3) :=
  let x : AddTerm (Fin 3 ⊕ Fin 3) := .var (.inl 0)
  let y : AddTerm (Fin 3 ⊕ Fin 3) := .var (.inl 1)
  let z : AddTerm (Fin 3 ⊕ Fin 3) := .var (.inl 2)
  let xx : AddTerm (Fin 3 ⊕ Fin 3) := .var (.inr 0)
  let yy : AddTerm (Fin 3 ⊕ Fin 3) := .var (.inr 1)
  let ss : AddTerm (Fin 3 ⊕ Fin 3) := .var (.inr 2)
  let sq := fun a b => squareFormula.call ![a,b]
  (sq x xx ⋏ sq y yy ⋏ sq (x⊞y) ss ⋏
    PositiveFormula.atom (.eqn ss ((xx⊞yy)⊞(z⊞z)))).quantify

private theorem square_call {α : Type} (a b : AddTerm α) {p : ℕ} (hp : 1<p) (v : α → ℕ) :
    (squareFormula.call ![a,b]).Realize p v ↔ b.eval v=(a.eval v)^2 := by
  rw [PositiveFormula.realize_call]
  have he : (fun i => (![a,b] i).eval v) = ![a.eval v,b.eval v] := by
    funext i
    fin_cases i <;> rfl
  rw [he,realize_square hp]

/-- Pasten–Pheidas–Vidaux, Theorem 4.3(1). One fixed positive existential
formula works uniformly in every characteristic. -/
theorem realize_multiplication {p : ℕ} (hp : 1<p) (x y z : ℕ) :
    multiplication.Realize p ![x,y,z] ↔ z=x*y := by
  unfold multiplication
  rw [PositiveFormula.realize_quantify]
  simp only [PositiveFormula.realize_conj,square_call _ _ hp,PositiveFormula.realize_atom,
    PositiveMatrix.Realize,AddTerm.eval,Sum.elim_inl,Sum.elim_inr,Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor
  · rintro ⟨w,hx,hy,hs,he⟩
    change w 2 = w 0 + w 1 + (z+z) at he
    nlinarith only [hx,hy,hs,he]
  · rintro rfl
    exact ⟨![x^2,y^2,(x+y)^2],rfl,rfl,rfl,by change (x+y)^2= x^2+y^2+(x*y+x*y); ring⟩

end Fpt.PPV
