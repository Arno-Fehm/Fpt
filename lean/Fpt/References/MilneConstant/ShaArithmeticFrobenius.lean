import Fpt.References.MilneConstant.ShaTorsionConstants
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.AbsoluteConstantDegree

/-! One arithmetic automorphism acts by the same nontrivial scalar on every level
of the constant elliptic curve's 2-primary torsion. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open Fpt.CharThree Fpt.EllipticGalois Fpt.EllipticReduction WeierstrassCurve.Affine FunctionField
attribute [local instance] Classical.decEq

variable (k : Type) {E S : Type} [Field k] [Field E] [Field S]
  [Algebra k E] [Algebra k S] [Algebra E S] [IsScalarTower k E S] [CharP k 3] [CharP S 3]

omit [Algebra k E] [IsScalarTower k E S] in
private theorem scalar_of_constant_frobenius (σ : Gal(S/E)) (d : ℕ)
    (power : ∀ c : separableClosure k S, σ (c : S) = (c : S) ^ (3 ^ (2*d)))
    (n : ℕ) (P : Points (constantModel E) S) (tors : (2 : ℤ)^n • P = 0) :
    σ • P = (-3 : ℤ)^d • P := by
  cases P with
  | zero =>
    change σ • (0 : Points (constantModel E) S) = (-3:ℤ)^d • (0 : Points (constantModel E) S)
    simp
  | some x y h =>
    have eqModel : (constantModel E).baseChange S = constantModel S := by
      simp [WeierstrassCurve.baseChange, constantModel, shortModel_map]
    let hs : (constantModel S).toAffine.Nonsingular x y := eqModel ▸ h
    have ht := congrArg (pointCongr eqModel) tors
    change (pointCongr eqModel) ((2 : ℤ)^n • (Point.some x y h)) = (pointCongr eqModel) 0 at ht
    rw [map_zsmul, map_zero, pointCongr_some] at ht
    obtain ⟨hx, hy⟩ := torsion_coordinates_mem_constants k n hs ht
    obtain ⟨_, e⟩ := constantFrobenius_pow_some (2*d) hs
    apply (pointCongr eqModel).injective
    change (pointCongr eqModel) (Point.some (σ x) (σ y) _) =
      (pointCongr eqModel) ((-3 : ℤ)^d • (Point.some x y h))
    erw [pointCongr_some eqModel, map_zsmul, pointCongr_some eqModel,
      ← constantFrobenius_even, e, Point.some.injEq]
    exact ⟨power ⟨x, hx⟩, power ⟨y, hy⟩⟩

/-- A lift of the squared arithmetic Frobenius acts on elliptic torsion and on
the geometric constants by two explicit, related powers. -/
theorem exists_arithmetic_scalar_and_power [dS : DecidableEq S] [Finite k] [IsSepClosed S] [IsGalois E S]
    (full : ∀ x : E, IsSeparable k x → x ∈ (algebraMap k E).range) :
    ∃ (s : Gal(S/E)) (d : ℕ), 0 < d ∧ Nat.card k = 3^d ∧
      (∀ n (P : Points (constantModel E) S), (2 : ℤ)^n • P = 0 → s • P = (-3 : ℤ)^d • P) ∧
      ∀ c : separableClosure k S, s (c : S) = (c : S) ^ (3 ^ (2*d)) := by
  have dEq : dS = Classical.decEq S := Subsingleton.elim _ _
  subst dS
  let : Fintype k := Fintype.ofFinite k
  obtain ⟨d, _, card⟩ := FiniteField.card k 3
  let F := FiniteField.frobeniusAlgEquivOfAlgebraic k (separableClosure k S)
  obtain ⟨s, hs⟩ := absoluteConstantRestriction_surjective k E S full (F^2)
  have power (c : separableClosure k S) : s (c : S) = (c : S) ^ (3 ^ (2*(d:ℕ))) := by
    have hres := AlgEquiv.restrictNormal_commutes (s.restrictScalars k) (separableClosure k S) c
    calc
      s (c : S) = (absoluteConstantRestriction k E S s c : S) := hres.symm
      _ = ((F^2) c : S) := congrArg (fun t : Gal(separableClosure k S/k) => (t c : S)) hs
      _ = (c : S) ^ (3 ^ (2*(d:ℕ))) := by
        change ((FiniteField.frobeniusAlgEquivOfAlgebraic k (separableClosure k S) ^ 2) c : S) = _
        rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
        change (c : S) ^ (Fintype.card k ^ 2) = _
        rw [card, ← pow_mul, Nat.mul_comm (d:ℕ)]
  exact ⟨s,d,d.pos,by simpa only [Nat.card_eq_fintype_card] using card,
    scalar_of_constant_frobenius k s d power, power⟩

/-- Take the square of a lift of arithmetic Frobenius of the full constant field.
Its scalar is `(-3)^d`, where the field has size `3^d`. -/
theorem exists_arithmetic_scalar [dS : DecidableEq S] [Finite k] [IsSepClosed S] [IsGalois E S]
    (full : ∀ x : E, IsSeparable k x → x ∈ (algebraMap k E).range) :
    ∃ (s : Gal(S/E)) (r : ℤ), r ≠ 1 ∧ ∀ (n : ℕ) (P : Points (constantModel E) S),
      (2 : ℤ)^n • P = 0 → s • P = r • P := by
  obtain ⟨s,d,hd,_,scalar,_⟩ := exists_arithmetic_scalar_and_power k (E:=E) (S:=S) full
  refine ⟨s,(-3 : ℤ)^d,?_,scalar⟩
  intro eq
  have bad : (3 : ℕ)^d = 1 := by simpa [Int.natAbs_pow] using congrArg Int.natAbs eq
  exact (Nat.ne_of_gt (one_lt_pow₀ (by decide : 1 < (3:ℕ)) (Nat.ne_of_gt hd))) bad

end
end Fpt.MilneConstant.ShaTate
