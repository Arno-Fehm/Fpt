import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! Removing inseparability from a finite generic lift over finite constants.
The Frobenius exponent is chosen even for the fixed supersingular curve. -/
namespace Fpt.MilneConstant.TateGraph
noncomputable section
variable (k F L : Type*) [Field k] [CharP k 3] [Fintype k] [Algebra (ZMod 3) k]
  [Field F] [Algebra k F] [Field L] [Algebra F L] [FiniteDimensional F L]
  [Algebra k L] [IsScalarTower k F L]

theorem exists_even_frobenius_into_separable_part :
    ∃ (m : ℕ) (j : L →ₐ[k] (separableClosure F L)),
      ∀ a : F, j (algebraMap F L a) = algebraMap F (separableClosure F L) (a ^ 3^(2*m)) := by
  let P := separableClosure F L
  let d := Module.finrank (ZMod 3) k
  let e := IsPurelyInseparable.exponent P L
  have hd : 0 < d := Module.finrank_pos
  have hc : Fintype.card k = 3^d := by rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card]
  let m := d * e
  have he : e ≤ 2*m := by
    change e ≤ 2*(d*e)
    have := Nat.mul_le_mul_right e hd
    omega
  have : CharP P 3 := charP_of_injective_algebraMap (algebraMap k P).injective 3
  let j := IsPurelyInseparable.iterateFrobenius P L 3 he
  have step (x : P) : j (algebraMap P L x) = x ^ 3^(2*m) :=
    IsPurelyInseparable.iterateFrobenius_algebraMap L 3 he x
  have fixed (x : k) : x ^ 3^(2*m) = x := by
    rw [show 2*m = d*(2*e) by dsimp [m]; ring, pow_mul, ← hc]
    exact FiniteField.pow_card_pow _ _
  let h : L →ₐ[k] P :=
    { toRingHom := j
      commutes' := fun x => by
        change j (algebraMap k L x) = _
        rw [IsScalarTower.algebraMap_apply k F L x,
          IsScalarTower.algebraMap_apply F P L, step,
          IsScalarTower.algebraMap_apply k F P x, ← map_pow, ← map_pow, fixed] }
  refine ⟨m,h,fun a => ?_⟩
  change j (algebraMap F L a) = _
  rw [IsScalarTower.algebraMap_apply F P L a, step,map_pow]

end
end Fpt.MilneConstant.TateGraph
