import Fpt.References.ProjectiveLineLocal
import Fpt.Section01.HeightDepth

/-! The symmetric Frobenius predicate in genus zero, in the form needed
for Sections 2.1 and 2.7. Two Artin–Schreier tests distinguish separating
rational functions, by testing at a simple point outside the zero set of a
single polynomial. -/
namespace Fpt
open Polynomial
open scoped Classical
noncomputable section

variable {k : Type*} [Field k] [Finite k] {p Q : ℕ} [hp : Fact p.Prime] [CharP k p]

theorem simple_geometric_g_zero_outside {u : RatFunc k} (hu : ∀ x : RatFunc k, x^p ≠ u)
    (s : ℕ) (hs : 0 < s) {S : Polynomial k} (hS : S ≠ 0)
    (hdeg : S.natDegree + 2*(ProjectiveLine.wronskian u.num u.denom).natDegree <
      (p^s-1)*height u) : ∃ t : AlgebraicClosure k,
      aeval t (gNumerator u.num u.denom (p^s)) = 0 ∧
      aeval t (gNumerator u.num u.denom (p^s)).derivative ≠ 0 ∧ aeval t u.denom ≠ 0 ∧
      aeval t S ≠ 0 := by
  let K := AlgebraicClosure k
  let i := algebraMap k K
  let A := u.num.map i
  let B := u.denom.map i
  let Q := p^s
  let Y := ((X : Polynomial K)^Q-X).roots.toFinset
  have hcard : Y.card = Q := projectiveLine_finiteFieldTargets s hs
  have hc : IsCoprime A B := u.isCoprime_num_denom.map (Polynomial.mapRingHom i)
  have hW : ProjectiveLine.wronskian A B ≠ 0 := by
    rw [show ProjectiveLine.wronskian A B = _ from projectiveLineWronskian_map i _ _]
    exact Polynomial.map_ne_zero (wronskian_ne_zero_of_no_pth_root hu)
  have hdeg' : (S.map i).natDegree + 2*(ProjectiveLine.wronskian A B).natDegree <
      (Y.card-1)*max A.natDegree B.natDegree := by
    simpa [A,B,hcard,Q,projectiveLineWronskian_map,natDegree_map,height] using hdeg
  obtain ⟨y,hy,t,ht,havoid⟩ := ProjectiveLine.exists_affine_simple_outside hc hW
    (Polynomial.map_ne_zero hS) Y hdeg'
  have hyQ : y^Q = y := by
    have hq : 1 < Q := Nat.one_lt_pow hs.ne' hp.out.one_lt
    have he := (mem_roots (FiniteField.X_pow_card_sub_X_ne_zero K hq)).mp
      (Multiset.mem_toFinset.mp hy)
    simpa [IsRoot.def,sub_eq_zero] using he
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
    obtain ⟨a,b,h⟩ := hc
    have he := congrArg (Polynomial.eval t) h
    simp [hAt,hz] at he
  have hd : A.derivative.eval t - y*B.derivative.eval t ≠ 0 := by
    simpa [H, IsRoot.def, derivative_mul] using hder
  have hcast : (Q : Polynomial k) = 0 := by
    rw [show Q = p^s from rfl, Nat.cast_pow, CharP.cast_eq_zero, zero_pow hs.ne']
  have h_eval (f : Polynomial k) : aeval t f = (f.map i).eval t := by rw [aeval_def,eval_map]
  have hD : aeval t (gNumerator u.num u.denom Q) = 0 := by
    rw [gNumerator,map_sub,map_mul,map_mul,map_pow,map_pow]
    simp only [h_eval]
    change A.eval t ^ Q * B.eval t - A.eval t * B.eval t^Q = 0
    rw [hAt,mul_pow,hyQ]
    ring
  have hnumW : aeval t (ProjectiveLine.wronskian u.num u.denom) ≠ 0 := by
    rw [h_eval,← projectiveLineWronskian_map]
    change (ProjectiveLine.wronskian A B).eval t ≠ 0
    simp only [ProjectiveLine.wronskian,eval_sub,eval_mul,hAt]
    intro hz
    apply (mul_ne_zero hBt hd)
    linear_combination hz
  have hden : aeval t u.denom ≠ 0 := by simpa only [h_eval] using hBt
  exact ⟨t,hD,gNumerator_derivative_at hcast t hD hden hnumW,hden,by simpa only [h_eval] using havoid⟩

omit [Finite k] hp [CharP k p] in
theorem fraction_cross_ne_zero {u v : RatFunc k} (hne : u ≠ v) :
    u.num*v.denom-v.num*u.denom ≠ 0 := by
  intro h
  apply hne
  conv_lhs => rw [← u.num_div_denom]
  conv_rhs => rw [← v.num_div_denom]
  apply (div_eq_div_iff (RatFunc.algebraMap_ne_zero u.denom_ne_zero)
    (RatFunc.algebraMap_ne_zero v.denom_ne_zero)).mpr
  simpa [mul_comm] using congrArg (algebraMap (Polynomial k) (RatFunc k)) (sub_eq_zero.mp h)

omit [Finite k] hp [CharP k p] in
theorem fraction_cross_degree (u v : RatFunc k) :
    (u.num*v.denom-v.num*u.denom).natDegree ≤ height u + height v := by
  apply (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact natDegree_mul_le.trans (Nat.add_le_add (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  · rw [Nat.add_comm (height u)]
    exact natDegree_mul_le.trans (Nat.add_le_add (Nat.le_max_left _ _) (Nat.le_max_right _ _))

theorem equal_separating_of_asTests {u v : RatFunc k} (hu : ¬HasRootAtDepth p u 1)
    (hv : ¬HasRootAtDepth p v 1) (hQpow : IsPower p Q) (hQ : 25 ≤ Q)
    (h₀ : asEquivalent p (asH0 Q u) (asH0 Q v))
    (h₁ : asEquivalent p (asH1 Q u) (asH1 Q v)) : u = v := by
  wlog hh : height v ≤ height u
  · exact (this hv hu hQpow hQ (asEquivalent_symm h₀) (asEquivalent_symm h₁) (by omega)).symm
  by_contra hne
  have hu' : ∀ x : RatFunc k, x^p ≠ u := fun x he => hu ⟨x,by simpa using he⟩
  have hv' : ∀ x : RatFunc k, x^p ≠ v := fun x he => hv ⟨x,by simpa using he⟩
  let cross := u.num*v.denom-v.num*u.denom
  let W := ProjectiveLine.wronskian v.num v.denom
  let S := W*v.denom*cross
  have hnW := wronskian_ne_zero_of_no_pth_root hv'
  have hnS : S ≠ 0 := mul_ne_zero (mul_ne_zero hnW v.denom_ne_zero) (fraction_cross_ne_zero hne)
  have hWv : W.natDegree < 2*height v := ProjectiveLine.affineWronskian_degree hnW
  have hWu : (ProjectiveLine.wronskian u.num u.denom).natDegree < 2*height u :=
    ProjectiveLine.affineWronskian_degree (wronskian_ne_zero_of_no_pth_root hu')
  have hvden : v.denom.natDegree ≤ height v := Nat.le_max_right _ _
  have hSdeg : S.natDegree ≤ W.natDegree + v.denom.natDegree + (height u + height v) :=
    natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le (fraction_cross_degree u v))
  obtain ⟨s,rfl⟩ := hQpow
  have hs : 0 < s := by cases s <;> simp_all
  have hnum := Nat.mul_le_mul_right (height u) (show 24 ≤ p^s-1 by omega)
  obtain ⟨t,hD,hD',hB,hS⟩ := simple_geometric_g_zero_outside hu' s hs hnS (by omega)
  have ha : aeval t W ≠ 0 ∧ aeval t v.denom ≠ 0 ∧ aeval t cross ≠ 0 := by
    simpa [S, not_or, and_assoc] using hS
  let P : Place k := geometricPlace t
  have hu₀ : P.PoleOfOrder (asH0 (p^s) u) 1 := by
    refine ⟨by decide,?_⟩
    have hg := g_eq_from_fraction u.num u.denom (p^s) u.denom_ne_zero
    rw [RatFunc.num_div_denom] at hg
    rw [asH0,one_div,map_inv₀,hg,map_div₀,map_pow,geometricPlace_unit t hB,one_pow,div_one,
      geometricPlace_simple t hD hD']
    simp
  have hcast : (↑(p^s) : Polynomial k) = 0 := by rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow hs.ne']
  exact asTests_impossible_at_unit_difference hp.out.one_lt (P := P)
    (geometricPlace_regular t hB) (geometricPlace_regular t ha.2.1) hu₀
    (geometricPlace_asH0_le hcast t ha.2.1 ha.1) (geometricPlace_diff_unit t hB ha.2.1 ha.2.2) h₀ h₁

theorem asTests_imply_orbit {u v : RatFunc k} (hu : ¬IsConstant u) (hv : ¬IsConstant v)
    (hQpow : IsPower p Q) (hQ : 25 ≤ Q)
    (h₀ : asEquivalent p (asH0 Q u) (asH0 Q v))
    (h₁ : asEquivalent p (asH1 Q u) (asH1 Q v)) : FrobOrbit p u v ∨ FrobOrbit p v u := by
  obtain ⟨d,a,rfl,_,ha⟩ := separating_root (p := p) hu
  obtain ⟨e,b,rfl,_,hb⟩ := separating_root (p := p) hv
  have haf := FrobOrbit.asTests Q (show FrobOrbit p a (a^p^d) from ⟨d,rfl⟩)
  have hbf := FrobOrbit.asTests Q (show FrobOrbit p b (b^p^e) from ⟨e,rfl⟩)
  have he := equal_separating_of_asTests ha hb hQpow hQ
    (asEquivalent_trans haf.1 (asEquivalent_trans h₀ (asEquivalent_symm hbf.1)))
    (asEquivalent_trans haf.2 (asEquivalent_trans h₁ (asEquivalent_symm hbf.2)))
  subst b
  rcases le_total d e with h | h
  · exact Or.inl ⟨e-d,by rw [← pow_mul,← pow_add,Nat.add_sub_of_le h]⟩
  · exact Or.inr ⟨d-e,by rw [← pow_mul,← pow_add,Nat.add_sub_of_le h]⟩

/-- The two Artin–Schreier classes agree exactly along the undirected
Frobenius orbit of a nonconstant rational function. -/
theorem asTests_iff_orbit {u v : RatFunc k} (hu : ¬IsConstant u) (hv : ¬IsConstant v)
    (hQpow : IsPower p Q) (hQ : 25 ≤ Q) :
    (asEquivalent p (asH0 Q u) (asH0 Q v) ∧ asEquivalent p (asH1 Q u) (asH1 Q v)) ↔
      FrobOrbit p u v ∨ FrobOrbit p v u := by
  refine ⟨fun h => asTests_imply_orbit hu hv hQpow hQ h.1 h.2,?_⟩
  rintro (h|h)
  · exact h.asTests Q
  · obtain ⟨h₀,h₁⟩ := h.asTests Q
    exact ⟨asEquivalent_symm h₀,asEquivalent_symm h₁⟩

theorem asH0_not_constant_class {u c : RatFunc k} (hu : ¬IsConstant u) (hc : IsConstant c)
    (hQpow : IsPower p Q) (hQ : 5 ≤ Q) : ¬asEquivalent p (asH0 Q u) c := by
  obtain ⟨d,y,rfl,_,hy⟩ := separating_root (p := p) hu
  have hroot : y^(p^0) = y := by simp
  obtain ⟨P,_,hP⟩ := exists_regular_pole_asH0 hQpow hQ hroot hy
  simp only [pow_zero] at hP
  exact fun h => not_asEquivalent_of_pole hp.out.one_lt hP (P.regular_constant hc)
    hp.out.not_dvd_one (asEquivalent_trans (FrobOrbit.asTests Q ⟨d,rfl⟩).1 h)

end
end Fpt
