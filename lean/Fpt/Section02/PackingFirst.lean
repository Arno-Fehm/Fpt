import Fpt.Section02.PackingConstruction
import Fpt.Section02.PowerGeometry
import Fpt.Section02.ConstantGenerator
import Fpt.References.SeparableFibers

/-! The first pole test of Proposition 2.26. The congruence at the simple
zeros of T^M-1 identifies the entire auxiliary polynomial value. -/
namespace Fpt.Encoding
open Polynomial
noncomputable section

variable {p ℓ Q : ℕ} [hp : Fact p.Prime] {Φ : BinaryFormula}
variable {k : Type} [Field k] [Finite k] [CharP k p]

omit [Finite k] in
/-- The height and valuation bounds for prime-field polynomials use the same
embedding of the prime field as their interpretation in the formula. -/
theorem height_primeEval_le (f : Polynomial (ZMod p)) (v : RatFunc k) :
    height (primeEval p f v) ≤ f.natDegree*height v := by
  change height (Fpt.primeEval v f) ≤ _
  rw [Fpt.primeEval_as_aeval]
  simpa using height_aeval_le (f.map (ZMod.castHom (dvd_refl p) k)) v

theorem regular_primeEval (P : Place k) {v : RatFunc k} (hv : P.Regular v) (f : Polynomial (ZMod p)) :
    P.Regular (primeEval p f v) := by
  change P.Regular (Fpt.primeEval v f)
  rw [Fpt.primeEval_as_aeval]
  exact Power.regular_aeval P hv _

theorem packed_first_test (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 25≤Q)
    {u W x₁ : RatFunc k} {Cw M N : ℕ} (hu : ¬IsConstant u) (hW : HeightBound p ℓ Q Φ Cw W u)
    (hM : ¬p ∣ M) (_hpos : 0<M) (fStar : Polynomial (ZMod p))
    (hdiv : X^M-1 ∣ (1+X)^N-fStar) (hsize : Cw+Q*fStar.natDegree < Q*(M-4))
    (he : ((g Q u)^M-1)*x₁=(W-(1+g Q u)^N)^ℓ) (ht : Φ.Holds x₁ u) :
    W = primeEval p fStar (g Q u) := by
  obtain ⟨d,v,rfl,_,hsep⟩ := separating_root (p := p) hu
  let D := p^d
  let γ₀ := g Q v
  let γ := g Q (v^D)
  have hD : 0<D := pow_pos hp.out.pos _
  have hγ : γ=γ₀^D := g_frob (p := p) ..
  obtain ⟨⟨w,hw⟩,hb⟩ := heightBound_sound hΦ hQp hQ hW (show HasRootAtDepth p (v^D) d from ⟨v,rfl⟩)
  let y := w-primeEval p fStar γ₀
  have hy : y^D = W-primeEval p fStar γ := by
    change (w-Fpt.primeEval γ₀ fStar)^(p^d)=W-Fpt.primeEval γ fStar
    rw [sub_pow_char_pow,hw,Fpt.primeEval_frob,hγ]
  have hhw : height w ≤ Cw*height v := by
    rw [← hw,height_pow,height_pow] at hb
    apply Nat.le_of_mul_le_mul_left _ hD
    calc
      D*height w ≤ Cw*(D*height v) := hb
      _ = D*(Cw*height v) := by ring
  have hheight : height y ≤ (Cw+Q*fStar.natDegree)*height v := by
    calc
      height y ≤ height w + height (primeEval p fStar γ₀) := height_sub_le .. 
      _ ≤ Cw*height v + fStar.natDegree*height γ₀ := Nat.add_le_add hhw (height_primeEval_le ..)
      _ = _ := by rw [show height γ₀=Q*height v from height_g _ (by omega)]; ring
  have hγsep : ¬HasRootAtDepth p γ₀ 1 := by
    simpa [Power.base,γ₀] using Power.base_separating hQp (by omega) false hsep
  let G : Polynomial k := X^M-C 1
  have hG : G.Separable := separable_X_pow_sub_C' p M 1 hM one_ne_zero
  obtain ⟨S,hcount,hplace⟩ := simple_fiber_places hγsep G hG
  have hcard : (M-4)*(Q*height v) ≤ S.card := by
    simpa only [G,natDegree_X_pow_sub_C,γ₀,height_g _ (show 1<Q by omega)] using hcount
  have hdeg : 0<height v := Nat.pos_of_ne_zero (fun hz => separating_nonconstant hsep ((height_eq_zero_iff _).mp hz))
  have hlt : height y < S.card := hheight.trans_lt ((Nat.mul_lt_mul_of_pos_right hsize hdeg).trans_le
    (by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hcard))
  by_contra hne
  have hy₀ : y ≠ 0 := by
    intro hz
    rw [hz,zero_pow hD.ne'] at hy
    exact hne (sub_eq_zero.mp hy.symm)
  have hcop : ¬ℓ ∣ D := fun h => (hΦ.prime.coprime_iff_not_dvd.mp hΦ.coprime) (hΦ.prime.dvd_of_dvd_pow h)
  obtain ⟨q,hq⟩ := hdiv
  have hqeval : (1+γ)^N-primeEval p fStar γ=(γ^M-1)*primeEval p q γ := by
    simpa [Fpt.primeEval,primeEval,eval₂_pow,eval₂_mul] using congrArg (Fpt.primeEval γ) hq
  apply hlt.not_ge
  simpa only [mul_one] using card_mul_le_height_of_geometric_zeros S hy₀ (D := 1) (by
    intro t ht'
    let P : Place k := geometricPlace t
    obtain ⟨hreg,hz⟩ := hplace t ht'
    have hval : P.val (γ₀^M-1)=WithZero.exp (-1 : ℤ) := by simpa [G,P] using hz
    have hregv := Power.regular_parameter_of_base (by omega : 1<Q) false
      (show P.Regular (Power.base Q false v) by simpa [Power.base,γ₀,P] using hreg)
    have hregu : P.Regular (v^D) := by
      change P.val (v^D) ≤ 1
      rw [map_pow]; exact pow_le_one₀ zero_le hregv
    have hregγ : P.Regular γ := by
      change P.val γ ≤ 1
      rw [hγ,map_pow]; exact pow_le_one₀ zero_le hreg
    have hden : P.val (γ^M-1)=WithZero.exp (-(D : ℤ)) := by
      have hbase : γ^M-1=(γ₀^M-1)^D := by
        rw [hγ,sub_pow_char_pow,one_pow,← pow_mul,← pow_mul,Nat.mul_comm]
      rw [hbase,map_pow,hval,← WithZero.exp_nsmul]
      congr 1; simp
    have hres := Power.residue_agreement hΦ P hregu ht hD hcop hden he
    have hsmall : P.val (γ^M-1)<1 := hden.trans_lt (WithZero.exp_lt_one_iff.mpr (by
      have : (0:ℤ)<D := by exact_mod_cast hD
      omega))
    have heval : P.val ((1+γ)^N-primeEval p fStar γ)<1 := by
      rw [hqeval,map_mul]
      exact (mul_le_of_le_one_right' (regular_primeEval P hregγ q)).trans_lt hsmall
    have hzero : P.val (W-primeEval p fStar γ)<1 := by
      rw [show W-primeEval p fStar γ = (W-(1+γ)^N)+((1+γ)^N-primeEval p fStar γ) by ring]
      exact P.val.map_add_lt hres heval
    rw [← hy,map_pow] at hzero
    have hvaly := (pow_lt_one_iff_of_nonneg zero_le hD.ne').mp hzero
    have hval₀ : P.val y ≠ 0 := (_root_.map_ne_zero _).mpr hy₀
    change P.val y ≤ WithZero.exp (-1 : ℤ)
    rw [← WithZero.exp_log hval₀,WithZero.exp_le_exp]
    rw [← WithZero.exp_log hval₀,WithZero.exp_lt_one_iff] at hvaly
    omega)

end
end Fpt.Encoding
