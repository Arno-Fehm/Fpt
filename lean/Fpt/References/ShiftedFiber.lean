import Fpt.References.ProjectiveLinePlaces

/-! The simple affine fiber lemma for the translate T^Q − T − b.
Its roots are distinct over the algebraic closure for every b in the constants. -/
namespace Fpt
open Polynomial
noncomputable section
variable {k : Type*} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

def shiftedNumerator (A B : Polynomial k) (Q : ℕ) (b : k) :=
  gNumerator A B Q - C b * B^Q * B

theorem shifted_eq_from_fraction (A B : Polynomial k) (Q : ℕ) (b : k) (hB : B ≠ 0) :
    g Q (algebraMap (Polynomial k) (RatFunc k) A / algebraMap _ _ B) - RatFunc.C b =
    algebraMap _ _ (shiftedNumerator A B Q b) / (algebraMap (Polynomial k) (RatFunc k) B)^(Q+1) := by
  rw [g_eq_from_fraction _ _ _ hB, shiftedNumerator, map_sub, map_mul, map_mul,
    map_pow, RatFunc.algebraMap_C, pow_succ]
  have hn := RatFunc.algebraMap_ne_zero hB
  field_simp

theorem exists_simple_shifted_zero [Finite k] {u : RatFunc k} (hu : ¬HasRootAtDepth p u 1)
    (s : ℕ) (hQ : 5 ≤ p^s) (b : k) : ∃ t : AlgebraicClosure k,
      aeval t (shiftedNumerator u.num u.denom (p^s) b) = 0 ∧
      aeval t (shiftedNumerator u.num u.denom (p^s) b).derivative ≠ 0 ∧ aeval t u.denom ≠ 0 := by
  classical
  let K := AlgebraicClosure k
  let i := algebraMap k K
  let A := u.num.map i
  let B := u.denom.map i
  let Q := p^s
  let F := (X : Polynomial K)^Q-X-C (i b)
  have hs : 0 < s := by cases s <;> simp_all
  have hQ' : 1 < Q := by dsimp [Q]; omega
  have hdeg₀ := FiniteField.X_pow_card_pow_sub_X_natDegree_eq K hs.ne' hp.out.one_lt
  have hdeg : F.natDegree = Q := by
    apply Eq.trans (natDegree_sub_eq_left_of_natDegree_lt (q := C (i b)) ?_) hdeg₀
    rw [natDegree_C, hdeg₀]
    omega
  have hsep : F.Separable := by
    rw [separable_def]
    have hcast : (Q : K) = 0 := by simp [Q,zero_pow hs.ne']
    have hd : F.derivative = -1 := by simp [F,derivative_X_pow,hcast]
    rw [hd]
    exact ⟨0,-1,by simp⟩
  have hcard : 5 ≤ F.roots.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree, hdeg]
    exact hQ
  have hc : IsCoprime A B := u.isCoprime_num_denom.map (Polynomial.mapRingHom i)
  have hW : ProjectiveLine.wronskian A B ≠ 0 := by
    rw [show ProjectiveLine.wronskian A B = _ from projectiveLineWronskian_map i _ _]
    exact Polynomial.map_ne_zero (wronskian_ne_zero_of_no_pth_root (p := p)
      (fun x he => hu ⟨x, by simpa using he⟩))
  obtain ⟨y,hy,t,ht⟩ := ProjectiveLine.exists_affine_simple hc hW F.roots.toFinset hcard
  have hF : F ≠ 0 := by intro h; simp [h] at hdeg; omega
  have heY := (mem_roots hF).mp (Multiset.mem_toFinset.mp hy)
  have hyQ : y^Q = y+i b := by
    have he : y^Q - y - i b = 0 := by simpa [F,IsRoot.def] using heY
    linear_combination he
  let H := A-C y*B
  have hnH : H ≠ 0 := ProjectiveLine.fiber_nonzero hW (some y)
  have hr : H.IsRoot t := (rootMultiplicity_pos hnH).mp (by change 0 < (A-C y*B).rootMultiplicity t; omega)
  have hder : ¬ H.derivative.IsRoot t := by
    intro h
    have hlt := (one_lt_rootMultiplicity_iff_isRoot hnH).mpr ⟨hr,h⟩
    change 1 < (A-C y*B).rootMultiplicity t at hlt
    omega
  have hAt : A.eval t = y*B.eval t := by simpa [H, IsRoot.def, sub_eq_zero] using hr
  have hBt : B.eval t ≠ 0 := by
    intro hz
    obtain ⟨a,c,h⟩ := hc
    have he := congrArg (Polynomial.eval t) h
    simp [hAt,hz] at he
  have hd : A.derivative.eval t - y*B.derivative.eval t ≠ 0 := by
    simpa [H, IsRoot.def, derivative_mul] using hder
  have hcast : (Q : Polynomial k) = 0 := by simp [Q,zero_pow hs.ne']
  have hd₁ : (u.num ^ Q).derivative = 0 := by simp [derivative_pow,hcast]
  have hd₂ : (u.denom ^ Q).derivative = 0 := by simp [derivative_pow,hcast]
  have h_eval (f : Polynomial k) : aeval t f = (f.map i).eval t := by rw [aeval_def,eval_map]
  refine ⟨t, ?_, ?_, ?_⟩
  · change aeval t (shiftedNumerator u.num u.denom Q b) = 0
    simp only [shiftedNumerator,gNumerator,map_sub,map_mul,map_pow,aeval_C]
    simp only [h_eval]
    change A.eval t ^ Q * B.eval t - A.eval t * B.eval t^Q - i b * B.eval t^Q * B.eval t = 0
    rw [hAt, mul_pow, hyQ]
    ring
  · change aeval t (shiftedNumerator u.num u.denom Q b).derivative ≠ 0
    simp only [shiftedNumerator,gNumerator,derivative_mul,derivative_C,hd₁,hd₂,
      zero_mul,mul_zero,zero_add,add_zero,map_mul,map_sub,map_pow,aeval_C]
    simp only [h_eval,← derivative_map]
    change A.eval t ^ Q * B.derivative.eval t - A.derivative.eval t * B.eval t ^ Q -
      i b * B.eval t ^ Q * B.derivative.eval t ≠ 0
    rw [hAt, mul_pow, hyQ]
    intro he
    apply (mul_ne_zero (pow_ne_zero Q hBt) hd)
    linear_combination -he
  · simpa only [h_eval] using hBt

/-- The zero is simple for the valuation normalized over the original constant field. -/
theorem exists_regular_shifted_zero [Finite k] {u : RatFunc k} (hu : ¬HasRootAtDepth p u 1)
    {Q : ℕ} (hpow : IsPower p Q) (hQ : 5 ≤ Q) (b : k) :
    ∃ P : Place k, P.Regular u ∧ P.val (g Q u - RatFunc.C b) = WithZero.exp (-1 : ℤ) := by
  obtain ⟨s,rfl⟩ := hpow
  obtain ⟨t,hD,hD',hB⟩ := exists_simple_shifted_zero hu s hQ b
  obtain ⟨P,hr,hval,hden⟩ := regular_place_of_simple_zero (A := u.num)
    ((Algebra.IsAlgebraic.isAlgebraic t).isIntegral) hD hD' hB
  rw [RatFunc.num_div_denom] at hr
  have hfrac := shifted_eq_from_fraction u.num u.denom (p^s) b u.denom_ne_zero
  rw [RatFunc.num_div_denom] at hfrac
  exact ⟨P,hr,by rw [hfrac,map_div₀,map_pow,hval,hden,one_pow,div_one]⟩

end
end Fpt
