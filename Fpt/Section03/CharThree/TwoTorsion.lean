import Fpt.Section03.CharThree.Isotrivial
import Fpt.Section03.CharThree.Resolvent
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-! The three roots of the cubic resolvent are exactly the nonzero geometric
two-torsion points. On the twist by t the coordinates of the root u are
(−tu,0). This description commutes with field automorphisms. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial
open WeierstrassCurve.Affine

variable {K : Type} [Field K] [CharP K 3] [DecidableEq K]

abbrev TwistCurve (a t : K) := (shortModel (t^2*a) (t^3*a)).toAffine

abbrev NonzeroTwoTorsion (W : WeierstrassCurve.Affine K) := {P : W.Point // P≠0 ∧ P+P=0}

omit [CharP K 3] [DecidableEq K] in
private theorem torsion_equation {a t u : K} (hu : (cubicResolvent a).IsRoot u) :
    (TwistCurve a t).Equation (-t*u) 0 := by
  rw [equation_iff]
  simp only [TwistCurve,shortModel,zero_mul,add_zero,WeierstrassCurve.toAffine]
  linear_combination t^3*((cubicResolvent_isRoot a u).1 hu)

def rootToTwoTorsion {a t : K} (ha : a≠0) (ht : t≠0) (u : {u : K // (cubicResolvent a).IsRoot u}) :
    NonzeroTwoTorsion (TwistCurve a t) := by
  have hΔ : (TwistCurve a t).Δ≠0 := by
    rw [TwistCurve,shortModel_discriminant]
    exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ ht) ha)
  let h : (TwistCurve a t).Nonsingular (-t*u.val) 0 :=
    (equation_iff_nonsingular_of_Δ_ne_zero hΔ).1 (torsion_equation u.property)
  exact ⟨Point.some _ _ h,Point.some_ne_zero _,Point.add_self_of_Y_eq (by simp [TwistCurve,shortModel,negY])⟩

theorem rootToTwoTorsion_bijective {a t : K} (ha : a≠0) (ht : t≠0) :
    Function.Bijective (rootToTwoTorsion ha ht) := by
  constructor
  · rintro ⟨u,hu⟩ ⟨v,hv⟩ he
    apply Subtype.ext
    have hxy := Point.some.inj (congrArg Subtype.val he)
    exact mul_left_cancel₀ (neg_ne_zero.mpr ht) hxy.1
  · rintro ⟨P,hne,htwo⟩
    cases P with
    | zero => exact (hne rfl).elim
    | some x y h =>
      have hyneg : y=(TwistCurve a t).negY x y := by
        by_contra hny
        rw [Point.add_self_of_Y_ne hny] at htwo
        exact Point.some_ne_zero _ htwo
      have hy : y=0 := by
        change y = -y-0*x-0 at hyneg
        have h3 : (3:K)=0 := CharP.cast_eq_zero _ 3
        have he : (2:K)≠0 := by rw [show (2:K)= -1 by linear_combination h3]; exact neg_ne_zero.mpr one_ne_zero
        exact (mul_eq_zero.mp (show (2:K)*y=0 by linear_combination hyneg)).resolve_left he
      subst y
      have hcurve := (equation_iff _ _).1 h.1
      change 0^2+0*x*0+0*0=x^3+0*x^2+(-(t^2*a))*x+t^3*a at hcurve
      let u := -x/t
      have hu : (cubicResolvent a).IsRoot u := by
        apply (cubicResolvent_isRoot a u).2
        dsimp [u]
        field_simp
        linear_combination hcurve
      refine ⟨⟨u,hu⟩,Subtype.ext ?_⟩
      have hx : -t*u=x := by dsimp [u]; field_simp
      change Point.some (-t*u) 0 _ = Point.some x 0 _
      simp only [hx]

def resolventEquivTwoTorsion {a t : K} (ha : a≠0) (ht : t≠0) :
    {u : K // (cubicResolvent a).IsRoot u} ≃ NonzeroTwoTorsion (TwistCurve a t) :=
  Equiv.ofBijective _ (rootToTwoTorsion_bijective ha ht)

/-- Over the ground field the simplicity condition on the sign polynomial
excludes nonzero two-torsion on every quadratic twist. -/
theorem no_twisted_two_torsion {k : Type} [Field k] [CharP k 3] [DecidableEq (RatFunc k)]
    {A P : k[X]} (hP : Irreducible P) (hA : P∣A) (hS : ¬P^2∣A)
    {t : RatFunc k} (ht : t≠0) :
    IsEmpty (NonzeroTwoTorsion (TwistCurve (algebraMap k[X] (RatFunc k) A) t)) := by
  let a := algebraMap k[X] (RatFunc k) A
  have ha : a≠0 := by
    have h := (IsFractionRing.injective k[X] (RatFunc k)).ne (show A≠0 from fun e => hS (e ▸ dvd_zero _))
    simpa [a] using h
  refine ⟨fun P => ?_⟩
  obtain ⟨⟨u,hu⟩,_⟩ := (rootToTwoTorsion_bijective ha ht).2 P
  have hR := resolvent_irreducible hP hA hS
  have hnone : (cubicResolvent a).roots=0 := (irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [cubicResolvent_degree]; decide) (by rw [cubicResolvent_degree])).1 hR
  have hm := (mem_roots (cubicResolvent_monic a).ne_zero).2 hu
  simp [hnone] at hm

end
end Fpt.CharThree
