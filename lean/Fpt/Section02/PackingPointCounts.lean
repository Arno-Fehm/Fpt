import Fpt.References.SeparableFibers
import Fpt.Section02.ConstantGenerator
import Fpt.Section02.ArithmeticModel
import Fpt.References.Pasten

/-! The second congruence in the packed evaluation predicate. A discrepancy
with the claimed polynomial value has a zero of order at least β at each
simple geometric zero of the separating parameter's Artin–Schreier value. -/
namespace Fpt.Encoding
open Polynomial Arithmetic
noncomputable section
variable {p ℓ Q : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]
variable {Φ : BinaryFormula}

private theorem weighted_test_regular (hΦ : IsPolePredicate p ℓ Φ) (P : Place k)
    {z u : RatFunc k} {d : ℕ} (hr : P.Regular u)
    (hg : P.val (g Q u) = WithZero.exp (-(p^d : ℕ) : ℤ))
    (hroot : HasRootAtDepth p z d) (hφ : Φ.Holds (g Q u*z^ℓ) u) : P.Regular z := by
  by_cases hz : z = 0
  · simp [hz,Place.Regular]
  let D : BinaryFormula := EFormula.atom 0 0
  have hzD : (numberDomain ℓ Q Φ D).Holds z u :=
    (numberDomain_iff ..).mpr ⟨hz,by simp [D,BinaryFormula.Holds],hφ⟩
  obtain ⟨n,hn⟩ := numberDomain_decode hΦ P hr hg (fun _ => hroot) hzD
  unfold Place.Regular
  rw [hn,hg]
  exact pow_le_one₀ zero_le (WithZero.exp_le_one_iff.mpr (neg_nonpos.mpr (Int.natCast_nonneg _)))

theorem packed_second_test (hΦ : IsPolePredicate p ℓ Φ) (hQp : IsPower p Q) (hQ : 25≤Q)
    {u x x₂ : RatFunc k} (hu : ¬IsConstant u) {Cx β : ℕ}
    (hx : HeightBound p ℓ Q Φ Cx x u) (_hβ : 0<β) (f fStar : Polynomial (ZMod p))
    (hdiv : X^(2*β) ∣ fStar-(1+X^β*f.comp (X^(Pasten.lambda p))))
    (hsize : Cx+Q*Pasten.lambda p*f.natDegree < β*(Q-4))
    (htest : ((g Q u)^β)^2*x₂ = Fpt.primeEval (g Q u) fStar-1-(g Q u)^β*x)
    (hφ : Φ.Holds (g Q u*x₂^ℓ) u) :
    x = Fpt.primeEval ((g Q u)^(Pasten.lambda p)) f := by
  obtain ⟨d,v,hv,_,hsep⟩ := separating_root (p := p) hu
  let q := p^d
  let γ := g Q v
  let Y := γ^β
  let l := Pasten.lambda p
  have hq : 0 < q := pow_pos hp.out.pos _
  have hγ : γ ≠ 0 := g_ne_zero_of_nonconstant (separating_nonconstant hsep) (by omega)
  have hY : Y ≠ 0 := pow_ne_zero _ hγ
  have hγq : g Q u = γ^q := by rw [← hv,g_frob (p := p)]
  have hYq : (g Q u)^β = Y^q := by rw [hγq,pow_right_comm]
  obtain ⟨⟨x₀,hx₀⟩,hheight⟩ := heightBound_sound hΦ hQp hQ hx
    (show HasRootAtDepth p u d from ⟨v,hv⟩)
  have hsmall : height x₀ ≤ Cx*height v := by
    rw [← hv,← hx₀,height_pow,height_pow] at hheight
    apply Nat.le_of_mul_le_mul_left _ hq
    simpa [q,Nat.mul_left_comm,Nat.mul_assoc] using hheight
  let z := (Fpt.primeEval γ fStar-1-Y*x₀)/Y^2
  have hz : z^q = x₂ := by
    apply (mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero q hY)) : _ → _)
    calc
      (Y^q)^2*z^q = (Y^2*z)^q := by rw [mul_pow,pow_right_comm Y 2 q]
      _ = (Fpt.primeEval γ fStar-1-Y*x₀)^q := by
        congr 1
        exact mul_div_cancel₀ _ (pow_ne_zero 2 hY)
      _ = Fpt.primeEval (g Q u) fStar-1-(g Q u)^β*x := by
        rw [sub_pow_char_pow,sub_pow_char_pow,mul_pow,one_pow,primeEval_frob,hx₀,hγq,← hYq,hγq]
      _ = (Y^q)^2*x₂ := by simpa only [hYq] using htest.symm
  let G : Polynomial k := X^Q-X
  obtain ⟨s,hs⟩ := hQp
  have hspos : 0<s := by
    cases s with
    | zero => simp [hs] at hQ
    | succ s => exact Nat.succ_pos s
  have hG : G.Separable := by
    rw [show G = X^(p^s)-X from by rw [← hs],separable_def]
    simp [derivative_pow,zero_pow hspos.ne']
    exact ⟨0,-1,by simp⟩
  have hdeg : G.natDegree = Q := by
    rw [show G = X^(p^s)-X from by rw [← hs],
      FiniteField.X_pow_card_pow_sub_X_natDegree_eq k hspos.ne' hp.out.one_lt,hs]
  have heval : aeval v G = γ := by simp [G,γ,g]
  obtain ⟨S,hcount,hpoints⟩ := simple_fiber_places hsep G hG
  rw [hdeg] at hcount
  let y := x₀-Fpt.primeEval (γ^l) f
  obtain ⟨H,hH⟩ := hdiv
  let E := Fpt.primeEval γ
  have hEx : E X = γ := by simp [E,Fpt.primeEval]
  have hEcomp : E (f.comp (X^l)) = Fpt.primeEval (γ^l) f := by
    simp [E,Fpt.primeEval,eval₂_comp]
  have hident : Y*(E H-z) = y := by
    have e := congrArg E hH
    simp only [map_sub,map_add,map_mul,map_one,map_pow,hEx] at e
    change E fStar-(1+Y*E (f.comp (X^l))) = γ^(2*β)*E H at e
    rw [hEcomp] at e
    change E fStar-(1+Y*Fpt.primeEval (γ^l) f) = γ^(2*β)*E H at e
    rw [Nat.mul_comm 2 β,pow_mul] at e
    change _ = Y^2*E H at e
    have ez : z*Y^2=E fStar-1-Y*x₀ := div_mul_cancel₀ _ (pow_ne_zero 2 hY)
    apply mul_left_cancel₀ hY
    dsimp only [y]
    linear_combination -e-ez
  have bound (t) (ht : t ∈ S) : (geometricPlace (k:=k) t).val y ≤ WithZero.exp (-(β:ℤ)) := by
    let P : Place k := geometricPlace t
    obtain ⟨hvr,hg⟩ := hpoints t ht
    rw [heval] at hg
    have hur : P.Regular u := by
      unfold Place.Regular
      rw [← hv,map_pow]
      exact pow_le_one₀ zero_le hvr
    have hgq : P.val (g Q u) = WithZero.exp (-(p^d : ℕ) : ℤ) := by
      rw [hγq,map_pow,hg,← WithZero.exp_nsmul]
      congr 1
      simp [q]
    have hzr := weighted_test_regular hΦ P hur hgq (show HasRootAtDepth p x₂ d from ⟨z,hz⟩) hφ
    have hzr' : P.Regular z := by
      by_contra he
      have e := one_lt_pow₀ (lt_of_not_ge he) hq.ne'
      rw [← map_pow,hz] at e
      exact e.not_ge hzr
    have hgr : P.Regular γ := hg.trans_le (WithZero.exp_le_one_iff.mpr (by decide))
    have hr : P.Regular (E H) := by
      change P.Regular (Fpt.primeEval γ H)
      rw [primeEval_as_aeval]
      exact P.regular_eval hgr _
    change P.val y ≤ _
    rw [← hident,map_mul]
    calc
      _ ≤ P.val Y := mul_le_of_le_one_right' (P.val.map_sub_le hr hzr')
      _ = _ := by rw [show P.val Y = P.val γ^β from map_pow ..,hg,← WithZero.exp_nsmul]; congr 1; simp
  have hbound : height y ≤ (Cx+Q*l*f.natDegree)*height v := by
    have hf : height (Fpt.primeEval (γ^l) f) ≤ f.natDegree*(l*(Q*height v)) := by
      rw [primeEval_as_aeval]
      simpa [height_pow,γ,height_g v (by omega : 1<Q)] using
        height_aeval_le (f.map (ZMod.castHom (dvd_refl p) k)) (γ^l)
    exact (height_sub_le ..).trans ((Nat.add_le_add hsmall hf).trans_eq (by ring))
  have hy : y = 0 := by
    by_contra hne
    have hn := card_mul_le_height_of_geometric_zeros S hne bound
    have hvpos : 0<height v := Nat.pos_of_ne_zero (fun e => separating_nonconstant hsep
      ((height_eq_zero_iff _).mp e))
    have hlt := Nat.mul_lt_mul_of_pos_right hsize hvpos
    have hcontra : β*(Q-4)*height v ≤ (Cx+Q*l*f.natDegree)*height v := calc
      _ = ((Q-4)*height v)*β := by ring
      _ ≤ S.card*β := Nat.mul_le_mul_right _ hcount
      _ ≤ _ := hn.trans hbound
    exact hlt.not_ge hcontra
  have hxv : x₀ = Fpt.primeEval (γ^l) f := sub_eq_zero.mp hy
  rw [← hx₀,hxv,primeEval_frob,hγq,pow_right_comm]

end
end Fpt.Encoding
