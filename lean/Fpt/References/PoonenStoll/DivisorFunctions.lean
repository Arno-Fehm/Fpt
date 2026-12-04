import Fpt.References.PoonenStoll.FunctionUnits
import Fpt.References.PoonenStoll.PointIdeals
import Fpt.References.PoonenStoll.OriginDivisor

/-! Functions associated to the divisors in the elliptic connecting map.
The kernel of the Abel sum on degree-zero divisors with rational support
maps canonically to nonzero rational functions modulo scalar factors. -/

namespace Fpt.PoonenStoll.PrincipalDivisors
open WeierstrassCurve.Affine Fpt.Kummer
open scoped nonZeroDivisors

noncomputable section
variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K)

private abbrev zeroSum := (FreeAbelianGroup.lift (id : W.Point → W.Point)).ker

private def asPrincipalIdeal : zeroSum W →+
    Additive (toPrincipalIdeal W.CoordinateRing W.FunctionField).range where
  toFun D := Additive.ofMul ⟨(divisorIdeal W D.val).toMul,
    (abelSum_eq_zero_iff W D.val).mp D.property⟩
  map_zero' := Subtype.ext (congrArg Additive.toMul (divisorIdeal W).map_zero)
  map_add' x y := Subtype.ext (congrArg Additive.toMul ((divisorIdeal W).map_add x.val y.val))

/-- The unique generator modulo scalars of the ideal of a divisor of Abel sum zero. -/
def functionClass : zeroSum W →+ Additive (FunctionsModConstants W) :=
  ((principalIdealEquiv W).symm.toMonoidHom.toAdditive).comp (asPrincipalIdeal W)

theorem functionClass_spec (D : zeroSum W) :
    (principalIdealEquiv W (functionClass W D).toMul).val = (divisorIdeal W D.val).toMul :=
  congrArg Subtype.val ((principalIdealEquiv W).apply_symm_apply _)

theorem functionClass_eq_mk (D : zeroSum W) (f : W.FunctionFieldˣ) :
    (functionClass W D).toMul = QuotientGroup.mk f ↔
      (divisorIdeal W D.val).toMul = toPrincipalIdeal W.CoordinateRing W.FunctionField f := by
  rw [← (principalIdealEquiv W).injective.eq_iff, ← Subtype.val_inj,
    functionClass_spec, principalIdealEquiv_mk]

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  [TopologicalSpace W.Point] [IsTopologicalAddGroup W.Point] [DistribMulAction Γ W.Point]
  (z : cocycles Γ W.Point)

/-- The coefficient map for point-supported principal divisors on the torsor of z,
in its chosen elliptic coordinates. -/
def functionOfPrincipalDivisor :
    (Divisor.abelMap z).ker →+ Additive (FunctionsModConstants W) :=
  (functionClass W).comp <|
    ((Divisor.degreeZero z).subtype.comp (Divisor.abelMap z).ker.subtype).codRestrict _ (fun D => D.property)

@[simp] theorem ideal_functionOfPrincipalDivisor (D : (Divisor.abelMap z).ker) :
    (principalIdealEquiv W (functionOfPrincipalDivisor W z D).toMul).val =
      (divisorIdeal W D.val.val).toMul := functionClass_spec W _

/-- In the chosen elliptic coordinates two point-supported principal divisors
with the same function modulo constants are equal, including the origin coefficient. -/
theorem functionOfPrincipalDivisor_injective : Function.Injective (functionOfPrincipalDivisor W z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro D hD
  apply Subtype.ext
  apply Subtype.ext
  apply eq_zero_of_divisorIdeal_of_degree W D.val.val _ D.val.property
  have h := ideal_functionOfPrincipalDivisor W z D
  rw [hD] at h
  simpa using h.symm

end
end Fpt.PoonenStoll.PrincipalDivisors
