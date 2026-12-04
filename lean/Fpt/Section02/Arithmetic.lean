import Fpt.FormulaOperations
import Fpt.References.PPV
import Fpt.Section02.Depth
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.FinCases

/-! Section 2.4. Translation of positive existential arithmetic into the ring
language. The parameter `u` is free. The valuation occurs only in the proof of
soundness, never in the formula constructed by `translate`. -/

namespace Fpt.Arithmetic
open MvPolynomial PPV
noncomputable section

variable {α β : Type}

def arithmeticTerm (γ : Term β) (var : α → Term β) : AddTerm α → Term β
  | .var i => var i
  | .zero => 1
  | .one => γ
  | .add a b => arithmeticTerm γ var a * arithmeticTerm γ var b

def arithmeticMatrix (F : EFormula (Fin 3)) (u γ : Term β) (var : α → Term β) :
    PositiveMatrix α → EFormula β
  | .eqn a b => EFormula.atom (arithmeticTerm γ var a) (arithmeticTerm γ var b)
  | .pdiv a b =>
    let A := arithmeticTerm γ var a
    let B := arithmeticTerm γ var b
    (F.call ![A, B, u]).disj (F.call ![B, A, u])
  | .conj f g => (arithmeticMatrix F u γ var f).conj (arithmeticMatrix F u γ var g)
  | .disj f g => (arithmeticMatrix F u γ var f).disj (arithmeticMatrix F u γ var g)

def allFin : (n : ℕ) → (Fin n → EFormula α) → EFormula α
  | 0, _ => EFormula.atom 0 0
  | n+1, f => (f 0).conj (allFin n (fun i => f i.succ))

theorem realize_allFin {R : Type*} [CommRing R] (n : ℕ) (f : Fin n → EFormula α)
    (v : α → R) : (allFin n f).Realize v ↔ ∀ i, (f i).Realize v := by
  induction n with
  | zero => simp [allFin]
  | succ n ih =>
    rw [allFin, EFormula.realize_conj, ih]
    constructor
    · rintro ⟨h₀,hs⟩ i
      exact Fin.cases h₀ hs i
    · exact fun h => ⟨h 0, fun i => h i.succ⟩

def parameter {n m : ℕ} : Term ((Fin n ⊕ Fin 1) ⊕ Fin m) := X (.inl (.inr 0))

def inputs {n m : ℕ} : Fin n ⊕ Fin m → Term ((Fin n ⊕ Fin 1) ⊕ Fin m) :=
  Sum.elim (fun i => X (.inl (.inl i))) (fun i => X (.inr i))

/-- Free ring variables consist of the numerical representatives and one field
parameter. Both kinds of numerical variables (free and bound) carry the guard. -/
def translate {n : ℕ} (Q : ℕ) (F : EFormula (Fin 3)) (N : BinaryFormula)
    (θ : PositiveFormula (Fin n)) : EFormula (Fin n ⊕ Fin 1) :=
  let free : EFormula ((Fin n ⊕ Fin 1) ⊕ Fin θ.witnesses) :=
    allFin n (fun i => N.call ![inputs (.inl i),parameter])
  let bound : EFormula ((Fin n ⊕ Fin 1) ⊕ Fin θ.witnesses) :=
    allFin θ.witnesses (fun j => N.call ![inputs (.inr j),parameter])
  ((free.conj bound).conj (arithmeticMatrix F parameter (parameter^Q-parameter)
    inputs θ.matrix)).quantify

variable {K : Type*} [Field K]
abbrev ev (v : β → K) := eval₂Hom (Int.castRingHom K) v

private theorem eval_vec₂ (v : β → K) (a b : Term β) :
    (fun i => ev v (![a,b] i)) = ![ev v a,ev v b] := by
  funext i
  fin_cases i <;> rfl

private theorem eval_vec₃ (v : β → K) (a b c : Term β) :
    (fun i => ev v (![a,b,c] i)) = ![ev v a,ev v b,ev v c] := by
  funext i
  fin_cases i <;> rfl

theorem eval_vecCons {n : ℕ} (v : β → K) (x : Term β) (xs : Fin n → Term β) :
    (fun i => ev v (Matrix.vecCons x xs i)) =
      Matrix.vecCons (ev v x) (fun i => ev v (xs i)) := by
  funext i
  exact Fin.cases rfl (fun j => rfl) i

theorem eval_vecEmpty (v : β → K) :
    (fun i => ev v ((![] : Fin 0 → Term β) i)) = ![] := funext (fun i => i.elim0)

/-- Canonical representatives evaluate the terms of Definition 2.17. -/
theorem term_canonical (γ : Term β) (var : α → Term β) (t : AddTerm α) (v : β → K)
    (a : α → ℕ) (h : ∀ i, ev v (var i) = (ev v γ)^(a i)) :
    ev v (arithmeticTerm γ var t) = (ev v γ)^(t.eval a) := by
  induction t with
  | var i => exact h i
  | zero => simp [arithmeticTerm, AddTerm.eval]
  | one => simp [arithmeticTerm, AddTerm.eval]
  | add s t hs ht => simp only [arithmeticTerm, AddTerm.eval, map_mul, pow_add, hs, ht]

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- The identity for orders is stated multiplicatively. For the normalized
valuation of the article the exponent on the right is its decoded integer. -/
theorem term_value (ν : Valuation K Γ) (γ : Term β) (var : α → Term β) (t : AddTerm α)
    (v : β → K) (a : α → ℕ)
    (h : ∀ i, ν (ev v (var i)) = ν (ev v γ)^(a i)) :
    ν (ev v (arithmeticTerm γ var t)) = ν (ev v γ)^(t.eval a) := by
  induction t with
  | var i => exact h i
  | zero => simp [arithmeticTerm, AddTerm.eval]
  | one => simp [arithmeticTerm, AddTerm.eval]
  | add s t hs ht => simp only [arithmeticTerm, AddTerm.eval, map_mul, pow_add, hs, ht]

theorem matrix_sound (p : ℕ) (ν : Valuation K Γ) (F : EFormula (Fin 3)) (u γ : Term β)
    (var : α → Term β) (v : β → K) (a : α → ℕ)
    (hF : ∀ x y : K, F.Realize ![x,y,ev v u] → ∃ j : ℕ, y = x ^ (p ^ j))
    (hinj : Function.Injective (fun n : ℕ => ν (ev v γ) ^ n))
    (hz : ∀ i, ν (ev v (var i)) = ν (ev v γ) ^ (a i)) (f : PositiveMatrix α) :
    (arithmeticMatrix F u γ var f).Realize v → f.Realize p a := by
  have ht := fun t => term_value ν γ var t v a hz
  have hdir (s t : AddTerm α) (hs : F.Realize ![ev v (arithmeticTerm γ var s),
        ev v (arithmeticTerm γ var t),ev v u]) :
      ∃ j : ℕ, t.eval a = s.eval a * p ^ j := by
    obtain ⟨j,hj⟩ := hF _ _ hs
    refine ⟨j, hinj ?_⟩
    change ν (ev v γ) ^ t.eval a = ν (ev v γ) ^ (s.eval a * p ^ j)
    rw [← ht t, hj, map_pow, ht s, pow_mul]
  induction f with
  | eqn s t =>
    intro h
    exact hinj <| (ht s).symm.trans ((congrArg ν ((EFormula.realize_atom ..).mp h)).trans (ht t))
  | pdiv s t =>
    simp only [arithmeticMatrix, EFormula.realize_disj, EFormula.realize_call]
    change _ → PDiv p _ _
    rw [eval_vec₃, eval_vec₃]
    exact Or.imp (hdir s t) (hdir t s)
  | conj f g hf hg =>
    intro h
    exact And.imp hf hg ((EFormula.realize_conj ..).mp h)
  | disj f g hf hg =>
    intro h
    exact Or.imp hf hg ((EFormula.realize_disj ..).mp h)

theorem matrix_complete (p : ℕ) (F : EFormula (Fin 3)) (u γ : Term β)
    (var : α → Term β) (v : β → K) (a : α → ℕ)
    (hF : ∀ x : K, ∀ j : ℕ, F.Realize ![x,x^(p^j),ev v u])
    (hz : ∀ i, ev v (var i) = (ev v γ) ^ (a i)) (f : PositiveMatrix α) :
    f.Realize p a → (arithmeticMatrix F u γ var f).Realize v := by
  have ht := fun t => term_canonical γ var t v a hz
  have hdir (s t : AddTerm α) (h : ∃ j, t.eval a = s.eval a * p ^ j) :
      F.Realize ![ev v (arithmeticTerm γ var s),ev v (arithmeticTerm γ var t),ev v u] := by
    obtain ⟨j,hj⟩ := h
    rw [ht, ht, hj, pow_mul]
    apply hF
  induction f with
  | eqn s t =>
    intro h
    exact (EFormula.realize_atom ..).mpr ((ht s).trans ((congrArg ((ev v γ)^·) h).trans (ht t).symm))
  | pdiv s t =>
    simp only [arithmeticMatrix, EFormula.realize_disj, EFormula.realize_call]
    rw [eval_vec₃, eval_vec₃]
    exact Or.imp (hdir s t) (hdir t s)
  | conj f g hf hg =>
    intro h
    exact (EFormula.realize_conj ..).mpr (And.imp hf hg h)
  | disj f g hf hg =>
    intro h
    exact (EFormula.realize_disj ..).mpr (Or.imp hf hg h)

def assignment {n m : ℕ} (z : Fin n → K) (u : K) (w : Fin m → K) :
    (Fin n ⊕ Fin 1) ⊕ Fin m → K := Sum.elim (Sum.elim z (fun _ => u)) w

@[simp] theorem ev_parameter {n m : ℕ} (z : Fin n → K) (u : K) (w : Fin m → K) :
    ev (assignment z u w) parameter = u := by simp [parameter, assignment]

@[simp] theorem ev_inputs {n m : ℕ} (z : Fin n → K) (u : K) (w : Fin m → K)
    (i : Fin n ⊕ Fin m) : ev (assignment z u w) (inputs i) = Sum.elim z w i := by
  cases i <;> simp [inputs, assignment]

theorem realize_translate {n : ℕ} (Q : ℕ) (F : EFormula (Fin 3)) (N : BinaryFormula)
    (θ : PositiveFormula (Fin n)) (z : Fin n → K) (u : K) :
    (translate Q F N θ).Realize (Sum.elim z (fun _ => u)) ↔
    ∃ w : Fin θ.witnesses → K, ((∀ i, N.Holds (z i) u) ∧ (∀ j, N.Holds (w j) u)) ∧
      (arithmeticMatrix F parameter (parameter^Q-parameter) inputs θ.matrix).Realize
        (assignment z u w) := by
  unfold translate
  rw [EFormula.realize_quantify]
  apply exists_congr
  intro w
  simp only [EFormula.realize_conj, realize_allFin, EFormula.realize_call]
  apply and_congr_left
  intro _
  change ((∀ i, N.Realize (fun a => ev (assignment z u w) (![inputs (.inl i), parameter] a))) ∧
          (∀ j, N.Realize (fun a => ev (assignment z u w) (![inputs (.inr j), parameter] a)))) ↔ _
  simp only [eval_vec₂, ev_inputs, ev_parameter, Sum.elim_inl, Sum.elim_inr, BinaryFormula.Holds]

/-- Proposition 2.18(a). Each guarded witness is decoded at the same valuation. -/
theorem translate_sound {n p Q : ℕ} (F : EFormula (Fin 3)) (N : BinaryFormula)
    (θ : PositiveFormula (Fin n)) (u : K) (ν : Valuation K Γ) (z : Fin n → K)
    (a : Fin n → ℕ) (hz : ∀ i, ν (z i) = ν (u^Q-u) ^ (a i))
    (decode : ∀ b : K, N.Holds b u → ∃ j : ℕ, ν b = ν (u^Q-u)^j)
    (hF : ∀ x y : K, F.Realize ![x,y,u] → ∃ j : ℕ, y = x ^ (p ^ j))
    (hinj : Function.Injective (fun n : ℕ => ν (u^Q-u)^n)) :
    (translate Q F N θ).Realize (Sum.elim z (fun _ => u)) → θ.Realize p a := by
  intro h
  obtain ⟨w,⟨_,hw⟩,hm⟩ := (realize_translate ..).mp h
  choose m hmval using fun i => decode (w i) (hw i)
  refine ⟨m, matrix_sound p ν F parameter (parameter^Q-parameter) inputs (assignment z u w)
    (Sum.elim a m) ?_ ?_ ?_ θ.matrix hm⟩
  · simpa only [ev_parameter] using hF
  · simpa only [map_sub, map_pow, ev_parameter] using hinj
  · rintro (i|i) <;> simp only [map_sub, map_pow, ev_parameter, ev_inputs, Sum.elim_inl,
      Sum.elim_inr] <;> first | exact hz i | exact hmval i

/-- Proposition 2.18(b), with canonical representatives for every bound witness. -/
theorem translate_complete {n p Q : ℕ} (F : EFormula (Fin 3)) (N : BinaryFormula)
    (θ : PositiveFormula (Fin n)) (u : K) (a : Fin n → ℕ)
    (guard : ∀ j : ℕ, N.Holds ((u^Q-u)^j) u)
    (hF : ∀ x : K, ∀ j : ℕ, F.Realize ![x,x^(p^j),u]) :
    θ.Realize p a →
      (translate Q F N θ).Realize (Sum.elim (fun i => (u^Q-u)^(a i)) (fun _ => u)) := by
  rintro ⟨w,hw⟩
  apply (realize_translate ..).mpr
  let z := fun i => (u^Q-u)^(a i)
  let b := fun i => (u^Q-u)^(w i)
  refine ⟨b, ⟨fun i => guard (a i), fun i => guard (w i)⟩,
    matrix_complete p F parameter (parameter^Q-parameter) inputs (assignment z u b)
      (Sum.elim a w) ?_ ?_ θ.matrix hw⟩
  · simpa only [ev_parameter] using hF
  · rintro (i|i) <;> simp only [map_sub, map_pow, ev_inputs, ev_parameter, Sum.elim_inl,
      Sum.elim_inr, z, b]

/-- The same translated formula with (u) in the last coordinate, for
substitution into higher-level field predicates. -/
def lastParameter {n : ℕ} (f : EFormula (Fin n ⊕ Fin 1)) : EFormula (Fin (n+1)) :=
  f.call (Sum.elim (fun i => X i.castSucc) (fun _ => X (Fin.last n)))

theorem realize_lastParameter {n : ℕ} (f : EFormula (Fin n ⊕ Fin 1))
    (v : Fin (n+1) → K) : (lastParameter f).Realize v ↔
      f.Realize (Sum.elim (fun i => v i.castSucc) (fun _ => v (Fin.last n))) := by
  rw [lastParameter,EFormula.realize_call]
  apply iff_of_eq
  congr 1
  funext i
  cases i <;> simp

/-- The existential formula for the domain in Definition 2.12. -/
def numberDomain (ℓ Q : ℕ) (Φ D : BinaryFormula) : BinaryFormula :=
  let z : Term (Fin 2) := X 0
  let u : Term (Fin 2) := X 1
  (EFormula.neAtom z 0).conj (D.conj (Φ.call ![(u^Q-u)*z^ℓ,u]))

theorem numberDomain_iff (ℓ Q : ℕ) (Φ D : BinaryFormula) (z u : K) :
    (numberDomain ℓ Q Φ D).Holds z u ↔ z ≠ 0 ∧ D.Holds z u ∧ Φ.Holds (g Q u*z^ℓ) u := by
  unfold numberDomain BinaryFormula.Holds
  simp only [EFormula.realize_conj, EFormula.realize_neAtom, EFormula.realize_call]
  rw [eval_vec₂]
  simp [g]

variable {p ℓ Q d : ℕ} [hp : Fact p.Prime] {Φ D : BinaryFormula}
variable {k : Type} [Field k] [Finite k] [CharP k p]

/-- The canonical representatives all satisfy the guard, using clause (ii)
only on a nonconstant parameter. -/
theorem numberDomain_canonical (hΦ : IsPolePredicate p ℓ Φ) (hQ : 1 < Q)
    {u : RatFunc k} (hu : ¬ IsConstant u)
    (hD : ∀ x, InPrimePolyRing p x u → D.Holds x u) (n : ℕ) :
    (numberDomain ℓ Q Φ D).Holds ((g Q u)^n) u := by
  let t := (Polynomial.X : Polynomial (ZMod p))^Q-Polynomial.X
  let e := Polynomial.eval₂RingHom (ZMod.castHom (dvd_refl p) (RatFunc k)) u
  have ht : e t = g Q u := by simp [t,e,g,Polynomial.eval₂_pow]
  have hn : InPrimePolyRing p ((g Q u)^n) u := ⟨t^n, by simpa [e,Polynomial.eval₂_pow] using congrArg (·^n) ht⟩
  apply (numberDomain_iff ..).mpr
  refine ⟨pow_ne_zero _ (g_ne_zero_of_nonconstant hu hQ), hD _ hn, hΦ.complete k _ _ hu ?_⟩
  refine ⟨t*(t^n)^ℓ, ?_⟩
  change e _ = _
  rw [map_mul,map_pow,map_pow,ht]

/-- Normalized valuation of a guarded (p^d)-th power. At a zero of order
(p^d) the pole test rules out every negative decoded integer. -/
theorem numberDomain_decode (hΦ : IsPolePredicate p ℓ Φ) {u z : RatFunc k}
    (P : Place k) (hreg : P.Regular u) (hγ : P.val (g Q u) = WithZero.exp (-(p^d : ℕ) : ℤ))
    (hD : D.Holds z u → HasRootAtDepth p z d)
    (hz : (numberDomain ℓ Q Φ D).Holds z u) :
    ∃ n : ℕ, P.val z = P.val (g Q u)^n := by
  obtain ⟨hz₀,hdepth,hpole⟩ := (numberDomain_iff ..).mp hz
  obtain ⟨y,hy⟩ := hD hdepth
  let B := p^d
  have hB : 0 < B := pow_pos hp.out.pos _
  have hy₀ : y ≠ 0 := fun he => hz₀ (by rw [← hy,he,zero_pow hB.ne'])
  let L := WithZero.log (P.val y)
  have hL : P.val y = WithZero.exp L := (WithZero.exp_log (by simpa using hy₀)).symm
  have hvz : P.val z = WithZero.exp ((B:ℤ)*L) := by
    rw [← hy, map_pow, hL, ← WithZero.exp_nsmul]
    rfl
  have hnonpos : L ≤ 0 := by
    by_contra! hpos
    let m := B*(ℓ*L.toNat-1)
    have hLnat : (L.toNat : ℤ) = L := Int.toNat_of_nonneg hpos.le
    have hLpos : 0 < L.toNat := by omega
    have hℓ := hΦ.prime.two_le
    have hprod : 1 < ℓ*L.toNat := by nlinarith
    have hmid : m + B = B*(ℓ*L.toNat) := by
      change B*(_-1)+B = _
      rw [← Nat.mul_succ]
      congr 1
      omega
    have hord : P.PoleOfOrder (g Q u*z^ℓ) m := by
      refine ⟨Nat.mul_pos hB (by omega), ?_⟩
      rw [map_mul,map_pow,hγ,hvz,← WithZero.exp_nsmul,← WithZero.exp_add]
      rw [WithZero.exp_inj]
      change -(B:ℤ)+(ℓ:ℤ)*((B:ℤ)*L) = (m:ℤ)
      have hh := congrArg (fun n : ℕ => (n:ℤ)) hmid
      push_cast at hh
      rw [hLnat] at hh
      linarith only [hh, mul_left_comm (ℓ:ℤ) (B:ℤ) L]
    have hd : ℓ ∣ m := hΦ.sound k _ _ hpole P hreg _ hord
    have hdB : ℓ ∣ B := (Nat.dvd_add_right hd).mp
      (hmid ▸ dvd_mul_of_dvd_right (dvd_mul_right ℓ _) _)
    exact (hΦ.prime.coprime_iff_not_dvd.mp hΦ.coprime) (hΦ.prime.dvd_of_dvd_pow hdB)
  refine ⟨(-L).toNat, ?_⟩
  rw [hvz,hγ,← WithZero.exp_nsmul]
  rw [WithZero.exp_inj]
  change (B:ℤ)*L = ((-L).toNat:ℤ)*(-(B:ℤ))
  rw [Int.toNat_of_nonneg (neg_nonneg.mpr hnonpos)]
  ring

end
end Fpt.Arithmetic
