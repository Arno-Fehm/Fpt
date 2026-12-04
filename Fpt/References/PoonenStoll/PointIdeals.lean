import Fpt.References.PoonenStoll.PrincipalDivisors

/-! A degree-zero divisor with rational support on a Weierstrass curve is
determined by its affine fractional ideal. The nonzero points give distinct
invertible maximal ideals. We only need uniqueness of products of these
particular ideals, over any coefficient field. -/

namespace Fpt.PoonenStoll.PrincipalDivisors
open WeierstrassCurve.Affine
open scoped nonZeroDivisors

noncomputable section
variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K)

private abbrev FinitePoint := {P : W.Point // P ≠ 0}

private def integralIdeal : FinitePoint W → Ideal W.CoordinateRing
  | ⟨.zero, h⟩ => (h rfl).elim
  | ⟨.some x y _, _⟩ => CoordinateRing.XYIdeal W x (Polynomial.C y)

omit [DecidableEq K] in
private theorem integralIdeal_coe (P : FinitePoint W) :
    ((integralIdeal W P : Ideal W.CoordinateRing) :
      FractionalIdeal W.CoordinateRing⁰ W.FunctionField) = (pointIdeal W P.val).val := by
  obtain ⟨P, hP⟩ := P
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h => exact (CoordinateRing.XYIdeal'_eq h).symm

omit [DecidableEq K] in
private theorem integralIdeal_maximal (P : FinitePoint W) : (integralIdeal W P).IsMaximal := by
  obtain ⟨P, hP⟩ := P
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h =>
    apply Ideal.Quotient.maximal_of_isField
    exact (CoordinateRing.quotientXYIdealEquiv (W' := W) (x := x) (y := Polynomial.C y)
      h.1).toRingEquiv.toMulEquiv.isField (Field.toIsField K)

private theorem integralIdeal_injective : Function.Injective (integralIdeal W) := by
  intro P Q h
  apply Subtype.ext
  apply Point.toClass_injective
  have he : pointIdeal W P.val = pointIdeal W Q.val := Units.ext (by
    rw [← integralIdeal_coe, ← integralIdeal_coe, h])
  have pointClass (R : W.Point) :
      Point.toClass R = Additive.ofMul (ClassGroup.mk W.FunctionField (pointIdeal W R)) := by
    cases R with
    | zero => exact (ClassGroup.mk W.FunctionField).map_one.symm
    | some => rfl
  rw [pointClass, pointClass, he]

private def productIdeal (s : Multiset (FinitePoint W)) :
    (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ :=
  (s.map fun P => pointIdeal W P.val).prod

omit [DecidableEq K] in
private theorem productIdeal_val (s : Multiset (FinitePoint W)) :
    (productIdeal W s).val =
      (((s.map (integralIdeal W)).prod : Ideal W.CoordinateRing) :
      FractionalIdeal W.CoordinateRing⁰ W.FunctionField) := by
  induction s using Multiset.induction_on with
  | empty => simp [productIdeal]
  | cons P s ih =>
    simpa [productIdeal, FractionalIdeal.coeIdeal_mul, integralIdeal_coe] using
      congrArg (fun I => (pointIdeal W P.val).val * I) ih

private theorem mem_of_productIdeal_eq {s t : Multiset (FinitePoint W)}
    (h : productIdeal W s = productIdeal W t) {P : FinitePoint W} (hP : P ∈ s) : P ∈ t := by
  have eqprod : (s.map (integralIdeal W)).prod = (t.map (integralIdeal W)).prod :=
    FractionalIdeal.coeIdeal_injective (R := W.CoordinateRing) (K := W.FunctionField) (by
      exact (productIdeal_val W s).symm.trans ((congrArg Units.val h).trans (productIdeal_val W t)))
  have prime := (integralIdeal_maximal W P).isPrime
  have hle := (prime.multiset_prod_map_le (integralIdeal W)).mpr ⟨P, hP, le_rfl⟩
  rw [eqprod] at hle
  obtain ⟨Q, hQ, hQP⟩ := (prime.multiset_prod_map_le (integralIdeal W)).mp hle
  have e := (integralIdeal_maximal W Q).eq_of_le prime.ne_top hQP
  exact (integralIdeal_injective W e) ▸ hQ

private theorem productIdeal_injective : Function.Injective (productIdeal W) := by
  classical
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro t h
    by_contra ht
    obtain ⟨P, hP⟩ := Multiset.exists_mem_of_ne_zero (Ne.symm ht)
    simpa using mem_of_productIdeal_eq W h.symm hP
  | cons P s ih =>
    intro t h
    have hP := mem_of_productIdeal_eq W h (Multiset.mem_cons_self P s)
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hP
    have hs : productIdeal W s = productIdeal W t := by
      apply mul_left_cancel (a := pointIdeal W P.val)
      simpa [productIdeal] using h
    rw [ih hs]

private def sumPoints (s : Multiset (FinitePoint W)) : FreeAbelianGroup W.Point :=
  (s.map fun P => FreeAbelianGroup.of P.val).sum

private theorem divisor_representation (D : FreeAbelianGroup W.Point) :
    ∃ (s t : Multiset (FinitePoint W)) (n : ℤ),
      D = sumPoints W s - sumPoints W t + n • FreeAbelianGroup.of 0 := by
  classical
  induction D using FreeAbelianGroup.induction_on with
  | zero => exact ⟨0, 0, 0, by simp [sumPoints]⟩
  | of P =>
    by_cases h : P = 0
    · exact ⟨0, 0, 1, by simp [h, sumPoints]⟩
    · exact ⟨{⟨P,h⟩}, 0, 0, by simp [sumPoints]⟩
  | neg P ih =>
    obtain ⟨s,t,n,h⟩ := ih
    exact ⟨t, s, -n, by rw [h, neg_smul]; abel⟩
  | add x y hx hy =>
    obtain ⟨s,t,n,rfl⟩ := hx
    obtain ⟨s',t',n',rfl⟩ := hy
    exact ⟨s+s', t+t', n+n', by simp only [sumPoints, Multiset.map_add, Multiset.sum_add, add_smul]; abel⟩

omit [DecidableEq K] in
private theorem divisorIdeal_sumPoints (s : Multiset (FinitePoint W)) :
    divisorIdeal W (sumPoints W s) = Additive.ofMul (productIdeal W s) := by
  induction s using Multiset.induction_on with
  | empty => simp [sumPoints, productIdeal]
  | cons P s ih =>
    simpa only [sumPoints, productIdeal, Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons,
      map_add, ofMul_mul, divisorIdeal, FreeAbelianGroup.lift_apply_of] using
      congrArg (Additive.ofMul (pointIdeal W P.val) + ·) ih

/-- The ideal on the affine chart and the degree recover a divisor with rational
support. In particular its affine ideal determines a degree-zero divisor. -/
theorem eq_zero_of_divisorIdeal_of_degree (D : FreeAbelianGroup W.Point)
    (hi : divisorIdeal W D = 0) (hd : FreeAbelianGroup.lift (fun _ : W.Point => (1 : ℤ)) D = 0) :
    D = 0 := by
  obtain ⟨s,t,n,rfl⟩ := divisor_representation W D
  have hz : divisorIdeal W (FreeAbelianGroup.of (0 : W.Point)) = 0 :=
    (FreeAbelianGroup.lift_apply_of _ _).trans rfl
  rw [map_add, map_sub, map_zsmul, hz, zsmul_zero, add_zero, sub_eq_zero,
    divisorIdeal_sumPoints, divisorIdeal_sumPoints] at hi
  have hs : s = t := productIdeal_injective W (congrArg Additive.toMul hi)
  subst t
  rw [sub_self, zero_add, map_zsmul, FreeAbelianGroup.lift_apply_of, zsmul_one] at hd
  have hn : n = 0 := by exact_mod_cast hd
  simp [hn]

end
end Fpt.PoonenStoll.PrincipalDivisors
