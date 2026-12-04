import Fpt.References.PoonenStoll.OriginFunctionField
import Fpt.References.PoonenStoll.FunctionUnits

/-! Pullback by translation descends to nonzero rational functions modulo
constant factors and composes according to the elliptic group law. -/
namespace Fpt.PoonenStoll.EllipticFunction
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine PrincipalDivisors
open scoped WeierstrassCurve.Affine
attribute [local instance] Classical.decEq
variable {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
local notation "F" => W.toAffine.FunctionField

def translateUnits (P : (W.toAffine⁄K).Point) : Fˣ →* Fˣ :=
  Units.map (translateFunction W P).toRingHom.toMonoidHom

def translateClasses (P : (W.toAffine⁄K).Point) :
    Additive (FunctionsModConstants W.toAffine) →+ Additive (FunctionsModConstants W.toAffine) :=
  (QuotientGroup.map _ _ (translateUnits W P) (by
    rintro u ⟨a, rfl⟩
    exact ⟨a, Units.ext ((translateFunction W P).commutes a.val).symm⟩)).toAdditive

@[simp] theorem translateClasses_mk (P : (W.toAffine⁄K).Point) (f : Fˣ) :
    translateClasses W P (Additive.ofMul (QuotientGroup.mk f)) =
      Additive.ofMul (QuotientGroup.mk (translateUnits W P f)) := rfl

omit [W.IsElliptic] in
/-- Scaling a unit by any nonzero base-field constant preserves the
rational-function class. -/
theorem class_eq_of_constant_mul (u v : Fˣ) (c : K) (hc : c ≠ 0)
    (h : u.val = algebraMap K F c * v.val) :
    (QuotientGroup.mk u : FunctionsModConstants W.toAffine) = QuotientGroup.mk v := by
  let a := Units.map (algebraMap K F).toMonoidHom (Units.mk0 c hc)
  let π := QuotientGroup.mk' (Units.map (algebraMap K F).toMonoidHom).range
  have ha : π a = 1 := (QuotientGroup.eq_one_iff a).mpr ⟨_, rfl⟩
  change π u = π v
  rw [show u = a * v from Units.ext h, map_mul, ha]
  exact one_mul (π v)

theorem translateClasses_add (P Q : (W.toAffine⁄K).Point) :
    translateClasses W (P + Q) = (translateClasses W P).comp (translateClasses W Q) := by
  apply AddMonoidHom.ext
  intro c
  obtain ⟨f, hf⟩ := QuotientGroup.mk'_surjective
    (Units.map (algebraMap K F).toMonoidHom).range (Additive.toMul c)
  have eq : c = Additive.ofMul (QuotientGroup.mk f) := congrArg Additive.ofMul hf.symm
  rw [eq]
  exact congrArg (fun u : Fˣ => Additive.ofMul (QuotientGroup.mk u : FunctionsModConstants W.toAffine))
    (Units.ext (DFunLike.congr_fun (translateFunction_add W P Q) f.val))

end
end Fpt.PoonenStoll.EllipticFunction
