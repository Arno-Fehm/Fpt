import Fpt.Section03.CharThree.Isotrivial
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.IsSepClosed

/-! Surjectivity of doubling on the actual elliptic curves used in §3.3.
The degree-four equation for the abscissa of a half has a root even over
a separably closed imperfect field of characteristic three. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial

/-- A polynomial over a separably closed field has a root whenever its
degree is not divisible by the characteristic. -/
theorem exists_root_of_char_not_dvd {K : Type*} [Field K] [IsSepClosed K]
    (p : ℕ) [CharP K p] (f : K[X]) (hd : ¬p ∣ f.natDegree) : ∃ u : K, f.IsRoot u := by
  classical
  contrapose! hd
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit f hf => simp [natDegree_eq_zero_of_isUnit hf]
  | mul g f hg hf ih =>
    have hg' := ih (fun u hu => hd u (by simp [IsRoot.def,hu.eq_zero]))
    have hf' : p ∣ f.natDegree := by
      rcases separable_or p hf with hs | ⟨_,r,_,hr⟩
      · obtain ⟨u,hu⟩ := IsSepClosed.exists_root f (degree_pos_of_irreducible hf).ne' hs
        exact (hd u (by simp [IsRoot.def,hu.eq_zero])).elim
      · rw [← hr,natDegree_expand]
        exact dvd_mul_left _ _
    rw [natDegree_mul hf.ne_zero hg]
    exact dvd_add hf' hg'

private theorem half_abscissa {K : Type} [Field K] [CharP K 3] [IsSepClosed K]
    (a b x : K) : ∃ u : K, a^2+(u-x)*(u^3-a*u+b)=0 := by
  let g : K[X] := X^3+(C (-a)*X+C b)
  have hg : g.natDegree=3 := by
    dsimp only [g]
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · exact (natDegree_linear_le.trans_lt (by decide : 1<3)).trans_eq (by simp)
  let f : K[X] := C (a^2)+(X-C x)*g
  have hg0 : g ≠ 0 := by intro h; simp [h] at hg
  have hdeg : ((X-C x)*g).natDegree=4 := by rw [natDegree_mul (X_sub_C_ne_zero x) hg0,natDegree_X_sub_C,hg]
  have hf : f.natDegree=4 := by
    dsimp only [f]
    rw [natDegree_add_eq_right_of_natDegree_lt (by rw [hdeg]; simp),hdeg]
  obtain ⟨u,hu⟩ := exists_root_of_char_not_dvd 3 f (by rw [hf]; decide)
  refine ⟨u,?_⟩
  simpa [IsRoot.def,f,g,sub_eq_add_neg,add_assoc] using hu

/-- Doubling on each smooth short model Y²=X³-aX+b is onto over a separably
closed field of characteristic three, in particular over the separable closure
of a global field or of any of its completions. -/
theorem double_surjective {K : Type} [Field K] [CharP K 3] [IsSepClosed K] [DecidableEq K]
    (a b : K) (ha : a ≠ 0) :
    Function.Surjective (nsmulAddMonoidHom (α := (shortModel a b).toAffine.Point) 2) := by
  let W := (shortModel a b).toAffine
  have : W.IsElliptic := shortModel_elliptic (b:=b) ha
  have h3 : (3 : K)=0 := CharP.cast_eq_zero K 3
  have h₂ : (2 : K)≠0 := fun h => by have := (CharP.cast_eq_zero_iff K 3 2).mp h; omega
  have : NeZero (2 : K) := ⟨h₂⟩
  rintro ( _ | ⟨x,y,hxy⟩ )
  · exact ⟨0,by change 2 • (0 : W.Point)=0; simp⟩
  obtain ⟨u,hu⟩ := half_abscissa a b x
  obtain ⟨v,hv⟩ := IsSepClosed.exists_pow_nat_eq (u^3-a*u+b) 2
  have hv0 : v ≠ 0 := by
    intro hz
    have hh : u^3-a*u+b=0 := by simpa [hz] using hv.symm
    simp [hh,ha] at hu
  have hns : W.Nonsingular u v := by
    apply W.equation_iff_nonsingular.mp
    rw [W.equation_iff]
    simpa [W,shortModel,sub_eq_add_neg] using hv
  let Q : W.Point := .some u v hns
  have hy : v ≠ W.negY u v := by
    intro h
    have h' : v = -v := by simpa [W,shortModel,WeierstrassCurve.Affine.negY] using h
    exact (mul_ne_zero h₂ hv0) (by linear_combination h')
  have hs : W.slope u u v v = -a/(2*v) := by
    rw [W.slope_of_Y_ne rfl hy]
    simp [W,shortModel,WeierstrassCurve.Affine.negY,h3,two_mul]
  have hx : W.addX u u (W.slope u u v v) = x := by
    rw [hs,WeierstrassCurve.Affine.addX]
    change (-a/(2*v))^2+0*(-a/(2*v))-0-u-u=x
    rw [zero_mul,add_zero,sub_zero]
    rw [show (2 : K)= -1 by linear_combination h3,neg_one_mul,neg_div_neg_eq]
    have hh : a^2+(u-x)*v^2=0 := by rwa [hv]
    field_simp
    linear_combination hh - u*v^2*h3
  have hpoint : Q+Q = .some _ _ (WeierstrassCurve.Affine.nonsingular_add hns hns (fun h => hy h.2)) :=
    WeierstrassCurve.Affine.Point.add_of_Y_ne hy
  obtain h | h := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := WeierstrassCurve.Affine.nonsingular_add hns hns (fun h => hy h.2)) (h₂ := hxy)).mp hx
  · exact ⟨Q,by change 2 • Q = _; rw [two_nsmul,hpoint,h]⟩
  · refine ⟨-Q,?_⟩
    change 2 • (-Q) = _
    rw [smul_neg,two_nsmul,hpoint,h,neg_neg]

end
end Fpt.CharThree
