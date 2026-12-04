import Fpt.References.PoonenStoll.ProductRigidification
import Fpt.References.PoonenStoll.LocalDivisorTransport
import Fpt.References.PoonenStoll.OriginClassTranslation

/-! Injectivity on rational functions modulo their respective constant
fields after extending coefficients. Angular normalization at the origin
gives descent without any separability hypothesis on the extension. -/

namespace Fpt.PoonenStoll.PrincipalDivisors
open WeierstrassCurve WeierstrassCurve.Affine AngularComponent
noncomputable section
variable {K L : Type*} [Field K] [Field L] (W : WeierstrassCurve K)
  {V : WeierstrassCurve L} (j : K →+* L) (e : W.map j = V)

def extendUnits : W.toAffine.FunctionFieldˣ →* V.toAffine.FunctionFieldˣ :=
  Units.map (EllipticFunction.extendFunction W j e).toMonoidHom

theorem extendUnits_constant (c : Kˣ) :
    extendUnits W j e (Units.map (algebraMap K W.toAffine.FunctionField).toMonoidHom c) =
      Units.map (algebraMap L V.toAffine.FunctionField).toMonoidHom (Units.map j.toMonoidHom c) :=
  Units.ext (EllipticFunction.extendFunction_constant W j e c.val)

theorem origin_extendUnits (f : W.toAffine.FunctionFieldˣ) :
    atOrigin V.toAffine (extendUnits W j e f) = Units.map j.toMonoidHom (atOrigin W.toAffine f) := by
  subst V
  exact atOrigin_map W.toAffine j f

def extendClasses : FunctionsModConstants W.toAffine →* FunctionsModConstants V.toAffine :=
  QuotientGroup.map _ _ (extendUnits W j e) (by
    rintro u ⟨c,rfl⟩
    exact ⟨_,(extendUnits_constant W j e c).symm⟩)

@[simp] theorem extendClasses_mk (f : W.toAffine.FunctionFieldˣ) :
    extendClasses W j e (QuotientGroup.mk f) = QuotientGroup.mk (extendUnits W j e f) := rfl

theorem rigidify_extendClasses (c : FunctionsModConstants W.toAffine) :
    rigidify V.toAffine (extendClasses W j e c) = extendUnits W j e (rigidify W.toAffine c) := by
  apply (rigidify_eq_iff _ _ _).mpr
  exact ⟨(extendClasses_mk W j e _).symm.trans (congrArg (extendClasses W j e) (mk_rigidify W.toAffine c)),
    (origin_extendUnits W j e _).trans ((congrArg (Units.map j.toMonoidHom) (atOrigin_rigidify W.toAffine c)).trans (map_one _))⟩

theorem extendClasses_injective : Function.Injective (extendClasses W j e) := by
  intro c d h
  have eq := (rigidify_extendClasses W j e c).symm.trans
    ((congrArg (rigidify V.toAffine) h).trans (rigidify_extendClasses W j e d))
  have hv := (EllipticFunction.extendFunction W j e).injective (congrArg Units.val eq)
  exact (mk_rigidify W.toAffine c).symm.trans
    ((congrArg (fun u : W.toAffine.FunctionFieldˣ => (QuotientGroup.mk u : FunctionsModConstants W.toAffine))
      (Units.ext hv)).trans (mk_rigidify W.toAffine d))

variable [DecidableEq K] [DecidableEq L] [W.IsElliptic] [V.IsElliptic]

theorem extendClasses_translate (P : W.toAffine.Point) (c : Additive (FunctionsModConstants W.toAffine)) :
    (extendClasses W j e).toAdditive (EllipticFunction.translateClasses W P c) =
      EllipticFunction.translateClasses V (EllipticFunction.extendGeometricPoint W j e P) ((extendClasses W j e).toAdditive c) := by
  obtain ⟨f,h⟩ := QuotientGroup.mk'_surjective (Units.map (algebraMap K W.toAffine.FunctionField).toMonoidHom).range c.toMul
  have equal : c = Additive.ofMul (QuotientGroup.mk f) := congrArg Additive.ofMul h.symm
  rw [equal]
  exact congrArg (fun u : V.toAffine.FunctionFieldˣ => Additive.ofMul (QuotientGroup.mk u : FunctionsModConstants V.toAffine))
    (Units.ext (EllipticFunction.extendFunction_translate W j e P f.val))

end
end Fpt.PoonenStoll.PrincipalDivisors
