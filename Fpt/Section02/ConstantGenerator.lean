import Fpt.References.ShiftedFiber
import Fpt.Section02.PoleComparison
import Fpt.Section01.HeightDepth
import Mathlib.FieldTheory.Finite.Valuation

/-! Why the Artin–Schreier test for the normal generator in Lemma 2.29
forces its minimal polynomial to vanish at the chosen constant. -/
namespace Fpt
open Polynomial
noncomputable section
variable {k : Type} [Field k] [Finite k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

/-- Reduction of polynomial values modulo a simple zero V-b. -/
theorem value_at_shifted_zero {P : Place k} {V : RatFunc k} (hV : P.Regular V)
    {b : k} (hv : P.val (V-RatFunc.C b) = WithZero.exp (-1 : ℤ))
    (M : Polynomial k) (hn : M.eval b ≠ 0) : P.val (aeval V M) = 1 := by
  obtain ⟨f,hf⟩ := X_sub_C_dvd_sub_C_eval (p := M) (a := b)
  have he := congrArg (aeval V) hf
  simp only [map_sub,aeval_C,aeval_X,map_mul] at he
  have e : aeval V M = (V - RatFunc.C b)*aeval V f + RatFunc.C (M.eval b) :=
    sub_eq_iff_eq_add.mp he
  have hunit : P.val (RatFunc.C (M.eval b)) = 1 := FiniteField.valuation_algebraMap_eq_one P.val _ hn
  rw [e,P.val.map_add_eq_of_lt_right, hunit]
  rw [map_mul,hv,hunit]
  calc
    _ ≤ WithZero.exp (-1 : ℤ) * 1 := mul_le_mul' le_rfl (P.regular_eval hV f)
    _ < 1 := by simp

theorem force_root_separating {Q : ℕ} (hpow : IsPower p Q) (hQ : 5 ≤ Q)
    {u : RatFunc k} (hu : ¬HasRootAtDepth p u 1) (b : k) (M H : Polynomial k)
    (hAS : asEquivalent p (aeval (g Q u) M / (g Q u - RatFunc.C b))
      (RatFunc.C b * aeval u H)) : M.eval b = 0 := by
  obtain ⟨P,hr,hval⟩ := exists_regular_shifted_zero hu hpow hQ b
  by_contra hn
  have hV : P.Regular (g Q u) := by
    have he : aeval u ((X : Polynomial k)^Q-X) = g Q u := by rw [map_sub,map_pow,aeval_X,g]
    rw [← he]
    exact P.regular_eval hr _
  have hnum := value_at_shifted_zero hV hval M hn
  have hpole : P.PoleOfOrder (aeval (g Q u) M / (g Q u - RatFunc.C b)) 1 := by
    refine ⟨Nat.one_pos, ?_⟩
    rw [map_div₀,hval,hnum]
    simp
  have hreg : P.Regular (RatFunc.C b * aeval u H) := by
    unfold Place.Regular
    rw [map_mul]
    exact (mul_le_mul' (P.regular_constant ⟨b,rfl⟩) (P.regular_eval hr H)).trans (by simp)
  exact not_asEquivalent_of_pole hp.out.one_lt hpole hreg hp.out.not_dvd_one hAS

/-- Evaluation of a prime-field polynomial commutes with any ring map. -/
def primeEval {R : Type*} [CommRing R] [CharP R p] (x : R) :
    Polynomial (ZMod p) →+* R := eval₂RingHom (ZMod.castHom (dvd_refl p) R) x

theorem map_primeEval {R S : Type*} [CommRing R] [CommRing S] [CharP R p] [CharP S p]
    (i : R →+* S) (x : R) (M : Polynomial (ZMod p)) :
    i (primeEval x M) = primeEval (i x) M := by
  have e : i.comp (primeEval x) = primeEval (i x) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,primeEval,coe_eval₂RingHom,eval₂_C]
      change (i.comp (ZMod.castHom (dvd_refl p) R)) a = ZMod.castHom (dvd_refl p) S a
      exact DFunLike.congr_fun (Subsingleton.elim _ _) a
    · simp [primeEval]
  exact DFunLike.congr_fun e M

theorem primeEval_frob {R : Type*} [CommRing R] [CharP R p] (x : R) (d : ℕ)
    (f : Polynomial (ZMod p)) : (primeEval x f)^(p^d) = primeEval (x^(p^d)) f :=
  map_primeEval (iterateFrobenius R p d) x f

omit [Finite k] in
theorem primeEval_as_aeval (u : RatFunc k) (f : Polynomial (ZMod p)) :
    primeEval u f = aeval u (f.map (ZMod.castHom (dvd_refl p) k)) := by
  rw [aeval_def,eval₂_map]
  have eqh : (algebraMap k (RatFunc k)).comp (ZMod.castHom (dvd_refl p) k) =
      ZMod.castHom (dvd_refl p) (RatFunc k) := Subsingleton.elim _ _
  rw [eqh]
  rfl

/-- The generator test for arbitrary nonconstant u. Simultaneously removing
the p^d powers from both sides is legitimate modulo Artin–Schreier images. -/
theorem force_generator_root {Q : ℕ} (hpow : IsPower p Q) (hQ : 5 ≤ Q) {u : RatFunc k}
    (hu : ¬IsConstant u) (b : k) (M H : Polynomial (ZMod p))
    (hAS : asEquivalent p (primeEval (g Q u) M / (g Q u - RatFunc.C b))
      (RatFunc.C b * primeEval u H)) : primeEval b M = 0 := by
  obtain ⟨d,y,hy,_,hsep⟩ := separating_root (p := p) hu
  obtain ⟨c,hc⟩ := (PerfectRing.bijective_frobenius (R := k) (p := p^d)).surjective b
  change c^(p^d) = b at hc
  let A := primeEval (g Q y) M / (g Q y - RatFunc.C c)
  let B := RatFunc.C c * primeEval y H
  have hA : A^(p^d) = primeEval (g Q u) M / (g Q u - RatFunc.C b) := by
    simp only [A,div_pow,sub_pow_char_pow,primeEval_frob,← map_pow RatFunc.C, hc,← g_frob (p := p),hy]
  have hB : B^(p^d) = RatFunc.C b * primeEval u H := by
    simp only [B,mul_pow,primeEval_frob,← map_pow RatFunc.C,hc,hy]
  rw [← hA, ← hB] at hAS
  have h₀ := asEquivalent_trans (asEquivalent_symm (asEquivalent_frob_pow A d))
    (asEquivalent_trans hAS (asEquivalent_frob_pow B d))
  simp only [A,B, primeEval_as_aeval] at h₀
  have hm := force_root_separating hpow hQ hsep c _ _ h₀
  have hh : primeEval c M = 0 := by simpa [primeEval,eval_map] using hm
  rw [← hc, ← primeEval_frob,hh,zero_pow (pow_ne_zero _ hp.out.ne_zero)]

end
end Fpt
