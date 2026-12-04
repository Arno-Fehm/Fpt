import Fpt.References.MilneTate.CupSplitKummerFunctions
import Fpt.References.MilneLocalEuler.TwoTorsion
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms

/-! A Weierstrass equation in completed-square form with four rational
points killed by two is the split cubic on its three rational abscissas. -/

namespace Fpt.MilneTate.SplitKummer
open WeierstrassCurve Fpt.Kummer Fpt.MilneLocalEuler
noncomputable section
attribute [local instance] Classical.decEq

private theorem coefficients {K : Type*} [Field K] {a b c r s t : K}
    (rs : r≠s) (rt : r≠t) (st : s≠t)
    (hr : r^3+a*r^2+b*r+c=0) (hs : s^3+a*s^2+b*s+c=0) (ht : t^3+a*t^2+b*t+c=0) :
    a = -(r+s+t) ∧ b=r*s+r*t+s*t ∧ c= -r*s*t := by
  have pair {x y : K} (ne : x≠y) (hx : x^3+a*x^2+b*x+c=0) (hy : y^3+a*y^2+b*y+c=0) :
      x^2+x*y+y^2+a*(x+y)+b=0 := by
    apply (mul_eq_zero.mp (show (x-y)*(x^2+x*y+y^2+a*(x+y)+b)=0 by linear_combination hx-hy)).resolve_left
    exact sub_ne_zero.mpr ne
  have h₁ := pair rs hr hs
  have h₂ := pair rt hr ht
  have q : r+s+t+a=0 := (mul_eq_zero.mp
    (show (s-t)*(r+s+t+a)=0 by linear_combination h₁-h₂)).resolve_left (sub_ne_zero.mpr st)
  have A : a = -(r+s+t) := by linear_combination q
  have B : b = r*s+r*t+s*t := by rw [A] at h₁; linear_combination h₁
  refine ⟨A,B,?_⟩
  rw [A,B] at hr
  linear_combination hr

theorem model_of_four {K : Type*} [Field K] [NeZero (2:K)] (E : WeierstrassCurve K)
    [E.IsElliptic] [E.IsCharNeTwoNF] (four : Nat.card (torsionTwo E.toAffine.Point) = 4) :
    ∃ r s t : K, r ≠ s ∧ r ≠ t ∧ s ≠ t ∧ E=model r s t := by
  classical
  let V := torsionTwo E.toAffine.Point
  let : Finite V := MilneGoodReduction.finite_two_torsion E.toAffine
  let R := {x : K // E.twoTorsionPolynomial.toPoly.IsRoot x}
  have c := Nat.card_congr (nonzeroTwoEquivRoots E.toAffine)
  have h : Nat.card R = 3 := by
    rw [← Nat.card_congr (Equiv.optionSubtypeNe (0 : V)),Finite.card_option] at four
    change Nat.card (NonzeroPoints V)+1=4 at four
    change Nat.card (NonzeroPoints V) = Nat.card R at c
    rw [←c]
    omega
  let e : Fin 3 ≃ R := ((Nat.equivFinOfCardPos (h ▸ (by decide : (3:ℕ)≠0))).trans (finCongr h)).symm
  let v (n : Fin 3) : K := (e n).1
  have inj : Function.Injective v := fun _ _ H => e.injective (Subtype.ext H)
  have eq (n : Fin 3) : (v n)^3+E.a₂*(v n)^2+E.a₄*v n+E.a₆=0 := by
    have H := (e n).2
    change E.twoTorsionPolynomial.toPoly.eval (v n)=0 at H
    rw [E.eval_toPoly_twoTorsionPolynomial,E.b₂_of_isCharNeTwoNF,E.b₄_of_isCharNeTwoNF,E.b₆_of_isCharNeTwoNF] at H
    exact (mul_eq_zero.mp (show ((2:K)*2)*((v n)^3+E.a₂*(v n)^2+E.a₄*v n+E.a₆)=0
      by linear_combination H)).resolve_left (mul_ne_zero (NeZero.ne _) (NeZero.ne _))
  have rs := inj.ne (by decide : (0:Fin 3)≠1)
  have rt := inj.ne (by decide : (0:Fin 3)≠2)
  have st := inj.ne (by decide : (1:Fin 3)≠2)
  obtain ⟨a,b,c⟩ := coefficients rs rt st (eq 0) (eq 1) (eq 2)
  exact ⟨v 0,v 1,v 2,rs,rt,st, WeierstrassCurve.ext E.a₁_of_isCharNeTwoNF a E.a₃_of_isCharNeTwoNF b c⟩

end
end Fpt.MilneTate.SplitKummer
