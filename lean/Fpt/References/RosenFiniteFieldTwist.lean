import Fpt.References.RosenPrimeArithmetic
import Mathlib.FieldTheory.Finite.Extension

/-! Constant extensions for the Frobenius twist of a function field. -/
namespace Fpt.Rosen
noncomputable section

variable {k L : Type*} [Field k] [Finite k] [Field L]
  [Algebra (RatFunc k) L] [Algebra (Polynomial k) L]
  [IsScalarTower (Polynomial k) (RatFunc k) L] [FunctionField k L]
  [IsGalois (RatFunc k) L] [Algebra k L] [IsScalarTower k (RatFunc k) L]

/-- The constant field embeds into a field of degree `r * orderOf σ`
when the degree `r` Frobenius realizes `σ` on algebraic constants. -/
theorem constant_degree_dvd (σ : Gal(L/RatFunc k)) (r : ℕ)
    (admissible : ∀ z : L, IsAlgebraic k z → σ z = z^(Nat.card k^r)) :
    Module.finrank k (algebraicClosure k L) ∣ r * orderOf σ := by
  let C := algebraicClosure k L
  let : Finite C := finite_full_constants k L
  let := Fintype.ofFinite k
  let f := FiniteField.frobeniusAlgEquivOfAlgebraic k C
  have iter (d : ℕ) (a : C) : (σ^d) (a : L) = (a : L)^(Nat.card k^(r*d)) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow,
        admissible _ (mem_algebraicClosure_iff.mp a.property), ← pow_mul, ← pow_add,
        Nat.mul_succ, Nat.add_comm (r*d) r]
  rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic k C]
  apply orderOf_dvd_iff_pow_eq_one.mpr
  ext a
  change ((f^(r*orderOf σ)) a : L) = (a : L)
  have eval : (f^(r*orderOf σ)) a = a^(Nat.card k^(r*orderOf σ)) := by
    rw [Nat.card_eq_fintype_card, AlgEquiv.coe_pow,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  rw [eval]
  have act := iter (orderOf σ) a
  rw [pow_orderOf_eq_one] at act
  exact act.symm

/-- Choose the field of definition `E` of the twist and a splitting
constant extension `F/E` of degree `orderOf σ`. The action of `σ` on
the embedded full constants is the Frobenius of `E`. -/
theorem exists_twist_constant_fields (σ : Gal(L/RatFunc k)) :
    ∃ (E F : Type) (_ : Field E) (_ : Field F) (_ : Finite E) (_ : Finite F)
      (_ : Algebra k E) (_ : Algebra k F) (_ : Algebra E F) (_ : IsScalarTower k E F),
      Module.finrank E F = orderOf σ ∧
      ∃ j : algebraicClosure k L →ₐ[k] F,
        ∀ a, j ((σ.restrictScalars k).algebraicClosure a) = (j a)^(Nat.card E) := by
  obtain ⟨p, hp⟩ := CharP.exists k
  let : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  obtain ⟨r, _, hr, admissible⟩ := exists_admissible_degree k L σ 0
  let : NeZero r := ⟨hr.ne'⟩
  let E := FiniteField.Extension k p r
  let : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  let : NeZero (orderOf σ) := ⟨(isOfFinOrder_of_finite σ).orderOf_pos.ne'⟩
  let F := FiniteField.Extension E p (orderOf σ)
  let : Algebra k F := ((algebraMap E F).comp (algebraMap k E)).toAlgebra
  let : IsScalarTower k E F := IsScalarTower.of_algebraMap_eq' rfl
  let : Finite (algebraicClosure k L) := finite_full_constants k L
  have degree : Module.finrank k F = r*orderOf σ := by
    rw [← Module.finrank_mul_finrank k E F, FiniteField.finrank_extension,
      FiniteField.finrank_extension]
  obtain ⟨j⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (degree ▸ constant_degree_dvd σ r admissible)
  refine ⟨E, F, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    FiniteField.finrank_extension _ _ _, j, fun a => ?_⟩
  have action : (σ.restrictScalars k).algebraicClosure a = a^(Nat.card k^r) :=
    Subtype.ext (admissible _ (mem_algebraicClosure_iff.mp a.property))
  rw [action, map_pow, FiniteField.natCard_extension]

/-- Arbitrarily large finite extensions of a finite field can be
chosen with relative degree one modulo a given positive degree. -/
theorem exists_progression_extension {k E : Type*} [Field k] [Finite k] [Field E] [Finite E]
    [Algebra k E] (m lower : ℕ) (hm : 0 < m) :
    ∃ (E' : Type) (_ : Field E') (_ : Finite E') (_ : Algebra E E')
      (_ : Algebra k E') (_ : IsScalarTower k E E'),
      Module.finrank E E' = 1 + m*lower ∧ lower ≤ Module.finrank k E' := by
  obtain ⟨p, hp⟩ := CharP.exists E
  let : Fact p.Prime := ⟨CharP.char_is_prime E p⟩
  let d := 1 + m*lower
  let : NeZero d := ⟨by dsimp [d]; omega⟩
  let E' := FiniteField.Extension E p d
  let : Algebra k E' := ((algebraMap E E').comp (algebraMap k E)).toAlgebra
  let : IsScalarTower k E E' := IsScalarTower.of_algebraMap_eq' rfl
  have degree : Module.finrank E E' = d := FiniteField.finrank_extension E p d
  refine ⟨E', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, degree, ?_⟩
  rw [← Module.finrank_mul_finrank k E E', degree]
  calc
    lower ≤ m*lower := Nat.le_mul_of_pos_left _ hm
    _ ≤ d := Nat.le_add_left _ _
    _ ≤ Module.finrank k E*d := Nat.le_mul_of_pos_left _ Module.finrank_pos

/-- Scalar Frobenius on the splitting constants is unchanged in the
extension degrees used for rational points of the descended curve. -/
theorem pow_card_progression {E F E' : Type*} [Field E] [Field F] [Field E']
    [Finite E] [Finite F] [Finite E'] [Algebra E F] [Algebra E E']
    (s : ℕ) (degree : Module.finrank E E' = 1 + Module.finrank E F*s) (x : F) :
    x^Nat.card E = x^Nat.card E' := by
  let := Fintype.ofFinite E
  let f := FiniteField.frobeniusAlgEquivOfAlgebraic E F
  have period : f^Module.finrank E F = 1 :=
    FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic E F ▸ pow_orderOf_eq_one f
  have power : f^Module.finrank E E' = f := by
    rw [degree, pow_add, pow_mul, period, one_pow, pow_one, mul_one]
  have eval (n : ℕ) : (f^n) x = x^(Nat.card E^n) := by
    rw [Nat.card_eq_fintype_card, AlgEquiv.coe_pow,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  rw [Module.natCard_eq_pow_finrank (K:=E) (V:=E'), ← eval, power]
  exact (by rw [← pow_one f, eval, Nat.pow_one])

end
end Fpt.Rosen
