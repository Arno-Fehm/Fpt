import Fpt.Section03.CharThree.FinitePoints
import Fpt.Section03.CharThree.Soundness

/-! The local part of the characteristic-three construction, at every place
of the rational function field and for arbitrary integral quartic parameters. -/

namespace Fpt.CharThree
noncomputable section
open Polynomial CompletedPlace

variable {k : Type} [Field k]

theorem value_at_infty {b : k[X]} (h : b≠0) :
    Valued.v (polynomialMap (none : Place k) b) = WithZero.exp (b.natDegree : ℤ) := by
  classical
  change Valued.v (inclusion none (algebraMap k[X] (RatFunc k) b))=_
  rw [value_inclusion]
  exact RatFunc.inftyValuation.polynomial k h

/-- A square of larger degree than the summand keeps its square class at infinity. -/
theorem infinity_square [CharP k 3] {b s : k[X]} (hs : s≠0)
    (hd : b.natDegree<2*s.natDegree) :
    ∃ y : FieldAt (none : Place k), y≠0 ∧ y^2=polynomialMap none (c b s) := by
  let J := polynomialMap (none : Place k)
  have hs' : J s≠0 := fun e => hs (polynomialMap_injective none (e.trans J.map_zero.symm))
  have hsmall : Valued.v (J b/(J s)^2)<1 := by
    by_cases hb : b=0
    · simp [hb]
    · rw [map_div₀,map_pow,value_at_infty hb,value_at_infty hs,← WithZero.exp_nsmul,
        ← WithZero.exp_sub,← WithZero.exp_zero,WithZero.exp_lt_exp]
      simp only [nsmul_eq_mul,Nat.cast_ofNat]
      omega
  obtain ⟨z,hz⟩ := square_one_add (none : Place k) _ hsmall
  have he : (J s*z)^2=J (c b s) := by
    rw [mul_pow,hz]
    simp only [c,map_add,map_pow]
    field_simp [hs']
    ring
  refine ⟨_,?_,he⟩
  intro hzero
  have e : c b s=0 := polynomialMap_injective none ((he.symm.trans (by simp [hzero])).trans J.map_zero.symm)
  have hdeg : (c b s).natDegree=2*s.natDegree :=
    (natDegree_add_eq_right_of_natDegree_lt (by rwa [natDegree_pow])).trans (natDegree_pow ..)
  rw [e,natDegree_zero] at hdeg
  omega

theorem large_frobenius {u : k[X]} (hu : 0<u.natDegree) (b : k[X]) :
    ∃ j : ℕ, b.natDegree < 2*(u^(3^j)).natDegree := by
  refine ⟨b.natDegree,?_⟩
  rw [natDegree_pow]
  have he := Nat.lt_pow_self (by decide : 1<3) (n:=b.natDegree)
  have hmul : 3^b.natDegree ≤ 3^b.natDegree * u.natDegree :=
    Nat.le_mul_of_pos_right _ hu
  omega

theorem degree_c {b s : k[X]} (hd : b.natDegree<2*s.natDegree) :
    (c b s).natDegree=2*s.natDegree := by
  unfold c
  rw [natDegree_add_eq_right_of_natDegree_lt (by rwa [natDegree_pow]),natDegree_pow]

theorem degree_G {a : k[X]} (ha : 0<a.natDegree) : (G a).natDegree=9*a.natDegree := by
  unfold G
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_pow]; omega),natDegree_pow]

/-- Both affine curves have a point with nonzero ordinate in each completed
field. The same Frobenius exponent works for every pair of integral choices. -/
theorem everywhere_locally_soluble [Finite k] [CharP k 3] {u : k[X]} (hu : 0<u.natDegree)
    (b : k[X]) :
    ∃ j : ℕ, let a := c b (u^(3^j))
      0<a.natDegree ∧ 0<(G a).natDegree ∧ ∀ (w₁ w₂ : k[X]) (P : Place k),
        NonzeroAffinePoint 1 (polynomialMap P (lambda (G a) w₁)) ∧
        NonzeroAffinePoint (polynomialMap P a) (polynomialMap P (lambda (G a) w₂)) := by
  obtain ⟨j,hj⟩ := large_frobenius hu b
  let s := u^(3^j)
  let a := c b s
  have hd : b.natDegree<2*s.natDegree := hj
  have ha : 0<a.natDegree := by rw [show a=c b s from rfl,degree_c hd]; omega
  have hg : 0<(G a).natDegree := by rw [degree_G ha]; omega
  have ha' : a≠0 := fun e => by simp [e] at ha
  have hg' : G a≠0 := fun e => by simp [e] at hg
  refine ⟨j,ha,hg,fun w₁ w₂ P => ⟨first_local_point _,?_⟩⟩
  change NonzeroAffinePoint (polynomialMap P a) (polynomialMap P (lambda (G a) w₂))
  cases P with
  | some ν => exact finite_local_point ν a w₂ ha' hg'
  | none =>
    have hs : s≠0 := by intro e; simp [e] at hd
    obtain ⟨y,hy,he⟩ := infinity_square hs hd
    exact ⟨0,y,hy,by simpa [quartic,a] using he⟩

end
end Fpt.CharThree
