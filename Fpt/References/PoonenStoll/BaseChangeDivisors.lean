import Fpt.References.PoonenStoll.DivisorFunctions
import Mathlib.RingTheory.FractionalIdeal.Extended

/-! Extension of a point-supported principal divisor and its rational function
to a larger coefficient field. This applies in particular to the embeddings
of separable closures chosen at the completions of the characteristic-three
function field. -/

namespace Fpt.PoonenStoll.PrincipalDivisors
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped nonZeroDivisors
noncomputable section

variable {K L : Type*} [Field K] [Field L] (W : WeierstrassCurve.Affine K) (ι : K →+* L)
local notation "R" => W.CoordinateRing
local notation "R'" => Affine.CoordinateRing (W.map ι)
local notation "F" => W.FunctionField
local notation "F'" => Affine.FunctionField (W.map ι)

/-- Extend the coordinates of a geometric point along a field embedding. -/
def extendPoint : W.Point → (W.map ι).Point
  | .zero => .zero
  | .some x y h => .some (ι x) (ι y) ((W.map_nonsingular ι.injective x y).mpr h)

private theorem chart_nonZeroDivisors :
    R⁰ ≤ Submonoid.comap (CoordinateRing.map W ι) R'⁰ :=
  nonZeroDivisors_le_comap_nonZeroDivisors_of_injective (CoordinateRing.map W ι)
    (CoordinateRing.map_injective (W' := W) ι.injective)

/-- Extension of an invertible fractional ideal of the elliptic affine chart. -/
def extendIdeal : (FractionalIdeal R⁰ F)ˣ →* (FractionalIdeal R'⁰ F')ˣ :=
  Units.map (FractionalIdeal.extendedHom' (K := F) F' (chart_nonZeroDivisors W ι)).toMonoidHom

/-- Extension of scalars on rational functions. -/
def extendFunction : F →+* F' :=
  IsFractionRing.map (CoordinateRing.map_injective (W' := W) ι.injective)

theorem extendIdeal_point (P : W.Point) :
    extendIdeal W ι (pointIdeal W P) = pointIdeal (W.map ι) (extendPoint W ι P) := by
  cases P with
  | zero => exact (extendIdeal W ι).map_one
  | some x y h =>
    apply Units.ext
    change (pointIdeal W (.some x y h)).val.extended F' (chart_nonZeroDivisors W ι) =
      (pointIdeal (W.map ι) (.some (ι x) (ι y) _)).val
    change (CoordinateRing.XYIdeal' (W := W) h).val.extended _ _ =
      (CoordinateRing.XYIdeal' (W := W.map ι) ((W.map_nonsingular ι.injective x y).mpr h)).val
    rw [CoordinateRing.XYIdeal'_eq, CoordinateRing.XYIdeal'_eq, FractionalIdeal.extended_coeIdeal_eq_map]
    congr 1
    rw [CoordinateRing.XYIdeal, CoordinateRing.XYIdeal, Ideal.map_span,
      Set.image_insert_eq, Set.image_singleton]
    simp only [CoordinateRing.XClass, CoordinateRing.YClass, CoordinateRing.map_mk,
      Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X, Polynomial.coe_mapRingHom]

/-- The ideal attached to a divisor commutes with extension of scalars. -/
theorem divisorIdeal_extend (D : FreeAbelianGroup W.Point) :
    (divisorIdeal (W.map ι) (FreeAbelianGroup.map (extendPoint W ι) D)).toMul =
      extendIdeal W ι (divisorIdeal W D).toMul := by
  have m : (divisorIdeal (W.map ι)).comp (FreeAbelianGroup.map (extendPoint W ι)) =
      (extendIdeal W ι).toAdditive.comp (divisorIdeal W) := by
    apply FreeAbelianGroup.lift_ext
    intro P
    change divisorIdeal _ (FreeAbelianGroup.map _ (FreeAbelianGroup.of P)) = _
    rw [FreeAbelianGroup.map_of_apply]
    simp only [AddMonoidHom.comp_apply, divisorIdeal, FreeAbelianGroup.lift_apply_of]
    exact congrArg Additive.ofMul (extendIdeal_point W ι P).symm
  exact congrArg Additive.toMul (DFunLike.congr_fun m D)

/-- If f generates the ideal of D, its image generates the ideal of the
extended divisor. Thus the local generator is determined modulo local scalars. -/
theorem generator_extend (D : FreeAbelianGroup W.Point) (f : Fˣ)
    (h : (divisorIdeal W D).toMul = toPrincipalIdeal R F f) :
    (divisorIdeal (W.map ι) (FreeAbelianGroup.map (extendPoint W ι) D)).toMul =
      toPrincipalIdeal R' F' (Units.map (extendFunction W ι).toMonoidHom f) := by
  rw [divisorIdeal_extend, h]
  apply Units.ext
  change ((toPrincipalIdeal R F f).val).extended F' (chart_nonZeroDivisors W ι) = _
  rw [coe_toPrincipalIdeal, coe_toPrincipalIdeal]
  exact FractionalIdeal.extended_spanSingleton F' (chart_nonZeroDivisors W ι) f.val

end
end Fpt.PoonenStoll.PrincipalDivisors
