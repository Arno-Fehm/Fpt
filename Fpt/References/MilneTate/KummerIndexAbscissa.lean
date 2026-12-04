import Fpt.References.MilneGoodReduction.GeometricHalving

/-! A rational abscissa solving the duplication equation determines
a rational half of a rational point away from two-torsion. This is the
algebraic part of halving in an arbitrary Weierstrass model near infinity. -/
namespace Fpt.MilneTate
noncomputable section
open Fpt.EllipticGalois Fpt.Kummer Polynomial WeierstrassCurve WeierstrassCurve.Affine
attribute [local instance] Classical.decEq

variable {K : Type} [Field K] [CharP K 3] (W : WeierstrassCurve K) [W.IsElliptic]
local notation "S" => SeparableClosure K

private theorem ordinate_for_abscissa (u : S) : ∃ v, (W.toAffine⁄S).Equation u v := by
  let E := W.map (algebraMap K S)
  let f : S[X] := X^2 + C (E.a₁*u+E.a₃)*X - C (u^3+E.a₂*u^2+E.a₄*u+E.a₆)
  have hd : f.natDegree = 2 := by dsimp [f]; compute_degree!
  obtain ⟨v,hv⟩ := Fpt.CharThree.exists_root_of_char_not_dvd 3 f (by rw [hd]; decide)
  refine ⟨v,(E.toAffine.equation_iff _ _).mpr ?_⟩
  have h : v^2+(E.a₁*u+E.a₃)*v-(u^3+E.a₂*u^2+E.a₄*u+E.a₆) = 0 := by
    simpa [f,Polynomial.IsRoot.def] using hv
  linear_combination h

variable [DecidableEq K] [DecidableEq (SeparableClosure K)]

private theorem fixed_ordinate {u : K} {v : S} (Q : (W.toAffine⁄S).Nonsingular (algebraMap K S u) v)
    {P : Points W K} (twoQ : (2:ℕ) • (Point.some _ _ Q : Points W S) = Point.baseChange K S P)
    (notTwo : (2:ℕ) • P ≠ 0) : ∃ w : K, algebraMap K S w = v := by
  let Z : Points W S := .some _ _ Q
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed v).mpr
  intro σ
  have hs : σ • Z = Z ∨ σ • Z = -Z := by
    apply (Point.X_eq_iff (h₂ := Q)).mp
    exact σ.commutes u
  rcases hs with h | h
  · exact (Point.some.inj h).2
  · exfalso
    apply notTwo
    apply (Point.map_injective (W':=W.toAffine) (Algebra.ofId K S))
    have twoZ : (2:ℕ) • Z = Point.baseChange K S P := twoQ
    have he : σ • ((2:ℕ) • Z) = (2:ℕ) • Z := by
      rw [twoZ]
      exact Point.map_baseChange σ.toAlgHom P
    rw [smul_comm,h,smul_neg,twoZ] at he
    let f : Points W K →+ Points W S := Point.baseChange K S
    exact (map_nsmul f 2 P).trans ((two_nsmul (f P)).trans
      ((neg_eq_iff_add_eq_zero.mp he).trans (map_zero f).symm))

/-- Geometric ordinate choices are exchanged by negation. If their
common abscissa is rational, precisely one choice doubles to a given
non-two-torsion point, and hence that choice is rational. -/
theorem rational_half_of_abscissa {x y u : K} (P : (W.toAffine⁄K).Nonsingular x y)
    (notTwo : (2:ℕ) • (Point.some _ _ P : Points W K) ≠ 0)
    (hu : u^4-W.b₄*u^2-2*W.b₆*u-W.b₈ =
      x*(4*u^3+W.b₂*u^2+2*W.b₄*u+W.b₆)) :
    ∃ (w : K) (Q : (W.toAffine⁄K).Nonsingular u w), (2:ℕ) • Point.some _ _ Q = .some x y P := by
  let j := algebraMap K S
  let E := W.map j
  let U := j u
  let p : Points W K := .some _ _ P
  let jP := Point.baseChange (W':=W.toAffine) K S
  obtain ⟨v,hv⟩ := ordinate_for_abscissa W U
  have hns : E.toAffine.Nonsingular U v := E.toAffine.equation_iff_nonsingular.mp hv
  have num : U^4-E.b₄*U^2-2*E.b₆*U-E.b₈ =
      j x*(4*U^3+E.b₂*U^2+2*E.b₄*U+E.b₆) := by
    simpa only [E,U,map_sub,map_mul,map_add,map_ofNat,map_pow,map_b₂,map_b₄,map_b₆,map_b₈]
      using congrArg j hu
  have hd : 4*U^3+E.b₂*U^2+2*E.b₄*U+E.b₆ ≠ 0 := by
    intro h
    rcases den_duplication_ne_zero_or_num_duplication_ne_zero hns with hn | hn
    · exact hn h
    · exact hn (num.trans (by rw [h,mul_zero]))
  have hy : v ≠ E.toAffine.negY U v := (den_duplication_eq_zero_iff hv).not.mp hd
  have hx : E.toAffine.addX U U (E.toAffine.slope U U v v) = j x := by
    exact (addX_self_of_Y_ne (W:=E.toAffine) hv hy).trans ((div_eq_iff hd).mpr num)
  let Q : Points W S := .some U v hns
  have hsum : Q+Q = .some _ _ (nonsingular_add hns hns (fun e => hy e.2)) := Point.add_of_Y_ne hy
  have hP := (W.toAffine.baseChange_nonsingular (Algebra.ofId K S).injective ..).mpr P
  have hsign : (2:ℕ) • Q = jP p ∨ (2:ℕ) • Q = -(jP p) := by
    rw [two_nsmul,hsum]
    exact (Point.X_eq_iff (h₁:=nonsingular_add hns hns (fun e => hy e.2)) (h₂:=hP)).mp hx
  obtain ⟨z,hz,h2⟩ : ∃ (z : S) (h : (W.toAffine⁄S).Nonsingular U z),
      (2:ℕ) • (Point.some _ _ h : Points W S) = jP p := by
    rcases hsign with h | h
    · exact ⟨v,hns,h⟩
    · refine ⟨E.toAffine.negY U v,(nonsingular_neg ..).mpr hns,?_⟩
      change (2:ℕ) • (-Q) = jP p
      exact (smul_neg (2:ℕ) Q).trans ((congrArg Neg.neg h).trans (neg_neg (jP p)))
  obtain ⟨w,hw⟩ := fixed_ordinate W hz h2 notTwo
  subst z
  have hQ : (W.toAffine⁄K).Nonsingular u w :=
    (W.toAffine.baseChange_nonsingular (Algebra.ofId K S).injective ..).mp hz
  refine ⟨w,hQ,Point.map_injective (W':=W.toAffine) (Algebra.ofId K S) ?_⟩
  exact (map_nsmul jP 2 _).trans h2

end
end Fpt.MilneTate
