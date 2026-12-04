import Fpt.References.RosenFunctionFieldFrobenius

/-! Finiteness of the affine fixed locus and change of the base field
in the numerical Weil bound. -/
namespace Fpt.Rosen
noncomputable section

namespace CoverGenerators
variable {k B : Type*} [Field k] [CommRing B] [Algebra (Polynomial k) B]
  [Algebra k B] [IsScalarTower k (Polynomial k) B]
  {E Ω : Type*} [Field E] [Finite E] [Field Ω] [Algebra k E] [Algebra k Ω]
  [Algebra E Ω] [IsScalarTower k E Ω] {σ : B ≃ₐ[Polynomial k] B}

/-- There are only finitely many twisted points, since every fiber over
the affine coordinate is finite and the base field of points is finite. -/
theorem finite_twistedPoints (T : CoverGenerators k B) : Finite (TwistedPoint k E Ω B σ) := by
  classical
  apply Finite.of_finite_univ
  apply Set.Finite.of_finite_fibers (TwistedPoint.base : TwistedPoint k E Ω B σ → E) (Set.toFinite _)
  intro a _
  by_contra h
  obtain ⟨s, inside, card⟩ := (show Set.Infinite _ from h).exists_subset_card_eq (T.degreeBound + 1)
  have filter : s.filter (fun p : TwistedPoint k E Ω B σ => p.base = a) = s :=
    Finset.filter_eq_self.mpr fun p hp => (inside hp).2
  have count := T.fiber_bound s a
  rw [filter, card] at count
  exact Nat.not_succ_le_self _ count

end CoverGenerators

variable {k L : Type*} [Field k] [Finite k] [Field L]
  [Algebra (RatFunc k) L] [Algebra (Polynomial k) L]
  [IsScalarTower (Polynomial k) (RatFunc k) L] [FunctionField k L] [IsGalois (RatFunc k) L]

theorem finite_integral_twistedPoints {E Ω : Type*} [Field E] [Finite E] [Field Ω]
    [Algebra k E] [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω] (σ : Gal(L/RatFunc k)) :
    Finite (IntegralTwistedPoint k L E Ω σ) := by
  let : Algebra k (IntegralModel k L) :=
    ((algebraMap (Polynomial k) (IntegralModel k L)).comp Polynomial.C).toAlgebra
  let : IsScalarTower k (Polynomial k) (IntegralModel k L) := IsScalarTower.of_algebraMap_eq' rfl
  exact CoverGenerators.finite_twistedPoints (CoverGenerators.ofFinite (k:=k) (B:=IntegralModel k L))

/-- Express a Weil lower bound over the fixed field of definition of
the twist in terms of the cardinality of the original constants. -/
theorem weil_lower_in_tower {E E' : Type*} [Field E] [Finite E] [Field E'] [Finite E']
    [Algebra k E] [Algebra E E'] [Algebra k E'] [IsScalarTower k E E']
    {betti points boundary : ℕ}
    (estimate : Nat.card E ^ Module.finrank E E' + 1 ≤
      points + betti * Nat.card E ^ (Module.finrank E E'/2+1) + boundary) :
    Nat.card k ^ Module.finrank k E' + 1 ≤
      points + (betti * Nat.card E) * Nat.card k ^ (Module.finrank k E'/2+1) + boundary := by
  let r := Module.finrank k E
  let d := Module.finrank E E'
  let q := Nat.card k
  have degree : r*d = Module.finrank k E' := Module.finrank_mul_finrank k E E'
  have cardE : Nat.card E = q^r := Module.natCard_eq_pow_finrank (K:=k) (V:=E)
  have cardE' : Nat.card E^d = q^Module.finrank k E' := by
    rw [cardE, ← pow_mul, degree]
  have le : r*(d/2) ≤ Module.finrank k E'/2 := by
    have h := Nat.mul_le_mul_left r (Nat.div_mul_le_self d 2)
    rw [← Nat.mul_assoc, degree] at h
    omega
  have errorTerm : betti * Nat.card E^(d/2+1) ≤
      betti * Nat.card E * q^(Module.finrank k E'/2+1) := by
    have square : Nat.card E^(d/2) = q^(r*(d/2)) := by rw [cardE, pow_mul]
    calc
      _ = betti * Nat.card E * q^(r*(d/2)) := by rw [pow_succ, square]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (show 0 < q from Finite.card_pos) (by omega))
  exact (congrArg (fun n : ℕ => n + 1) cardE').symm.le.trans
    (estimate.trans (Nat.add_le_add_right (Nat.add_le_add_left errorTerm _) _))

end
end Fpt.Rosen
