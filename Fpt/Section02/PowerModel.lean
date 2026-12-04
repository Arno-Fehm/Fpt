import Fpt.Section02.ArithmeticModel
import Fpt.Section02.Power
import Fpt.Section02.PolynomialHeights

/-! The two field-valued exponent predicates with their arithmetic
relations instantiated, and their behavior on polynomial inputs. -/
namespace Fpt.Power
open Polynomial Arithmetic
noncomputable section
variable {p ℓ Q : ℕ} [hp : Fact p.Prime] {Φ : BinaryFormula} {F : EFormula (Fin 3)}
variable {k : Type} [Field k] [Finite k] [CharP k p]

def exponentRelation (p : ℕ) := Classical.choose (DPRM.exponent_formula p)
def sizeRelation (p Q : ℕ) := Classical.choose (DPRM.power_size_formula p Q)

theorem exponent_iff (v : Fin 2 → ℕ) : (exponentRelation p).Realize p v ↔ v 1 = p^(v 0) := by
  have h : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  simpa only [exponentRelation,← h] using Classical.choose_spec (DPRM.exponent_formula p) hp.out.one_lt (v 0) (v 1)

theorem size_iff (v : Fin 4 → ℕ) : (sizeRelation p Q).Realize p v ↔
    v 3=v 2*v 0 ∧ v 1+v 0*Q<(p^(v 2)-5)*Q := by
  have h : v = ![v 0,v 1,v 2,v 3] := by funext i; fin_cases i <;> rfl
  simpa only [sizeRelation,← h] using Classical.choose_spec (DPRM.power_size_formula p Q)
    hp.out.one_lt (v 0) (v 1) (v 2) (v 3)

def syncTest (p ℓ Q : ℕ) (Φ : BinaryFormula) (F : EFormula (Fin 3)) :=
  sync Q (interpreted p ℓ Q Φ F (exponentRelation p)) F

def powerTest (p ℓ Q : ℕ) (Φ : BinaryFormula) (F : EFormula (Fin 3)) :=
  power ℓ (interpreted p ℓ Q Φ F (sizeRelation p Q)) (heightTest p ℓ Q Φ F)
    (syncTest p ℓ Q Φ F) Φ

theorem syncTest_complete (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 1<Q)
    (hF : IsDirectedFrob p F) (s : RatFunc k) {u : RatFunc k} (hu : ¬IsConstant u) (n : ℕ) :
    (syncTest p ℓ Q Φ F).Realize ![s,s^(p^n),(g Q u)^n,u] := by
  apply sync_complete
  · have h := interpreted_complete hΦ hQp hQ hF (exponentRelation p) u hu ![n,p^n]
      ((exponent_iff _).mpr rfl)
    convert h using 1
    funext i
    fin_cases i <;> rfl
  · exact fun x j => (hF.nonconstant k _ _ _ hu).mpr ⟨j,rfl⟩

theorem syncTest_sound (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 25≤Q)
    (hF : IsDirectedFrob p F) {u s s' z : RatFunc k} (hu : ¬IsConstant u)
    {n d : ℕ} {P : Place k} (mark : Marked p Q u d P) (hz : P.val z=P.val (g Q u)^n)
    (h : (syncTest p ℓ Q Φ F).Realize ![s,s',z,u]) : s'=s^(p^n) := by
  have hγ : P.val (g Q u)<1 := by
    rw [mark.value,WithZero.exp_lt_one_iff]
    exact neg_neg_of_pos (by exact_mod_cast pow_pos hp.out.pos d)
  have hpositive : 0<P.val (g Q u) := mark.value ▸ WithZero.exp_pos
  have hone : P.val (g Q u-1)=1 := (P.val.map_sub_eq_of_lt_right (by simpa using hγ)).trans (map_one _)
  have hnc : ¬IsConstant (g Q u-1) := by
    intro hc
    have he := (height_eq_zero_iff _).mpr hc
    rw [show g Q u-1=g Q u+RatFunc.C (-1:k) by simp [sub_eq_add_neg], height_add_constant,
      height_g u (by omega)] at he
    exact hu ((height_eq_zero_iff _).mp ((Nat.mul_eq_zero.mp he).resolve_left (by omega)))
  refine sync_sound _ _ P.val s s' z u hpositive hγ.ne hone
    (injective_pow_of_transcendental k (transcendental_of_nonconstant hnc)) ?_
    (fun x y h => (hF.nonconstant k x y u hu).mp h) h
  intro t ht
  obtain ⟨a,ha,he⟩ := interpreted_sound hΦ hQp hQ hF (exponentRelation p) ![z,t,u] hu mark ht
  have hn : a 0=n := mark.injective ((ha 0).symm.trans hz)
  have hm := (exponent_iff a).mp he
  rw [hn] at hm
  exact (show P.val t=P.val (g Q u)^(a 1) from ha 1).trans (by rw [hm])

/-- Choosing a sufficiently large Frobenius period is effective even at n=0. -/
theorem exists_period (C n : ℕ) (hQ : 0<Q) : ∃ m : ℕ, C+n*Q < (p^m-5)*Q := by
  let m := C+n*Q+6
  have h := Nat.lt_pow_self (n := m) hp.out.one_lt
  have hstep : C+n*Q < p^m-5 := by omega
  exact ⟨m,hstep.trans_le (Nat.le_mul_of_pos_right _ hQ)⟩

theorem powerTest_complete (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 25≤Q)
    (hF : IsDirectedFrob p F) {u b : RatFunc k} (hu : ¬IsConstant u)
    (hb : InPrimePolyRing p b u) (n : ℕ) :
    (powerTest p ℓ Q Φ F).Realize ![b,b^n,(g Q u)^n,u] := by
  obtain ⟨f,hf⟩ := hb
  let ev := eval₂RingHom (ZMod.castHom (dvd_refl p) (RatFunc k)) u
  change ev f=b at hf
  obtain ⟨C,hC⟩ := heightBound_of_primePolyRing hΦ (by omega : 1<Q) hu
    (show InPrimePolyRing p (b^n) u from ⟨f^n,show ev (f^n)=b^n by rw [map_pow,hf]⟩)
  obtain ⟨m,hm⟩ := exists_period (p := p) C n (by omega : 0<Q)
  let B := p^m
  let γ := g Q u
  let a := b^(H B n)
  have hnum := frobenius_difference_dvd f B n
  have hdiv := hnum.trans (dvd_pow_self (f^n-f^(H B n)) hΦ.prime.ne_zero)
  obtain ⟨x₁,h₁⟩ := hdiv
  have he₁ : (b^B-b)*ev x₁=(b^n-a)^ℓ := by
    simpa [a,map_mul,map_pow,map_sub,hf] using (congrArg ev h₁).symm
  let x₂ := ∑ i ∈ Finset.range n, f^i
  have he₂ : (b-1)*ev x₂=b^n-1 := by simpa [x₂,hf] using geometric_witness b n
  have hs := interpreted_complete hΦ hQp (by omega) hF (sizeRelation p Q) u hu ![n,C,m,m*n]
    ((size_iff _).mpr ⟨rfl,hm⟩)
  have hsize : (interpreted p ℓ Q Φ F (sizeRelation p Q)).Realize
      ![γ^n,γ^C,γ^m,γ^(m*n),u] := by
    convert hs using 1
    funext i
    fin_cases i <;> rfl
  have hmul : B^n=p^(m*n) := (pow_mul ..).symm
  apply (power_iff ..).mpr
  refine ⟨γ^C,γ^m,γ^(m*n),a,a^B,b^(B^n),b^B,ev x₁,ev x₂,power_balance b B n,hsize,
    heightTest_complete hΦ hQp hQ hF (hC C le_rfl),syncTest_complete hΦ hQp (by omega) hF a hu m,
    ?_,syncTest_complete hΦ hQp (by omega) hF b hu m,he₁,hΦ.complete k _ u hu ⟨x₁,rfl⟩,
    he₂,hΦ.complete k _ u hu ⟨x₂,rfl⟩⟩
  simpa only [hmul] using syncTest_complete hΦ hQp (by omega) hF b hu (m*n)

end
end Fpt.Power
