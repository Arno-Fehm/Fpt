import Fpt.References.PoonenStoll.AngularComponent
import Fpt.References.PoonenStoll.DivisorFunctions

/-! Rigidifying a principal function at the point at infinity. A divisor
of Abel sum zero has a unique function of angular component one, including
when this point itself lies in the support of the divisor. -/

namespace Fpt.PoonenStoll.PrincipalDivisors
open WeierstrassCurve.Affine AngularComponent
noncomputable section
variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)
local notation "F" => W.FunctionField
private abbrev scalar : Kˣ →* Fˣ := Units.map (algebraMap K F).toMonoidHom

def rigidifyUnit : Fˣ →* Fˣ := (MonoidHom.id Fˣ) / (scalar W).comp (atOrigin W)

theorem rigidifyUnit_apply (f : Fˣ) : rigidifyUnit W f = f / scalar W (atOrigin W f) := rfl

theorem rigidifyUnit_constant (c : Kˣ) : rigidifyUnit W (scalar W c) = 1 := by
  rw [rigidifyUnit_apply, atOrigin_scalar, div_self']

/-- Choose the unique representative of a function class with leading
coefficient one. This is a group homomorphism, so choices compose. -/
def rigidify : FunctionsModConstants W →* Fˣ :=
  QuotientGroup.lift _ (rigidifyUnit W) (by rintro u ⟨c,rfl⟩; exact rigidifyUnit_constant W c)

@[simp] theorem rigidify_mk (f : Fˣ) : rigidify W (QuotientGroup.mk f) = f / scalar W (atOrigin W f) := rfl

@[simp] theorem atOrigin_rigidify (f : FunctionsModConstants W) : atOrigin W (rigidify W f) = 1 := by
  obtain ⟨f,rfl⟩ := QuotientGroup.mk'_surjective (scalar W).range f
  change atOrigin W (rigidify W (QuotientGroup.mk f)) = 1
  rw [rigidify_mk, map_div, atOrigin_scalar, div_self']

@[simp] theorem mk_rigidify (f : FunctionsModConstants W) : QuotientGroup.mk (rigidify W f) = f := by
  let π := QuotientGroup.mk' (scalar W).range
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (scalar W).range f
  change π (rigidify W (QuotientGroup.mk u)) = π u
  rw [rigidify_mk, map_div, show π (scalar W (atOrigin W u)) = 1 from
    (QuotientGroup.eq_one_iff _).mpr ⟨_,rfl⟩, div_one]

theorem rigidify_eq_iff (c : FunctionsModConstants W) (f : Fˣ) :
    rigidify W c = f ↔ QuotientGroup.mk f = c ∧ atOrigin W f = 1 := by
  constructor
  · rintro rfl
    exact ⟨mk_rigidify W c, atOrigin_rigidify W c⟩
  · rintro ⟨rfl,h⟩
    rw [rigidify_mk,h,map_one,div_one]

end
end Fpt.PoonenStoll.PrincipalDivisors
