import Fpt.References.PoonenStoll.AngularTwisted
import Fpt.References.PoonenStoll.EllipticTorsors

/-! Local solubility of a Sha torsor splits the constant Brauer map at every place. -/

namespace Fpt.PoonenStoll.HomogeneousSpace
noncomputable section
open Fpt.CharThree Fpt.Kummer Fpt.EllipticGalois Fpt.CompletedPlace
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
/-- State injectivity on an abstract function field before specializing the
cohomology groups to the completed Weierstrass model. -/
def ConstantsInjective {K L : Type*} [Field K] [Field L] [Algebra (SeparableClosure K) L]
    (ρ : Brauer.FunctionFieldAction K L) : Prop := Function.Injective ρ.constantHTwo

private theorem constantsInjective_fixed {K : Type} [Field K] (W : WeierstrassCurve K)
    [W.IsElliptic] (z : cocycles Gal(SeparableClosure K/K) (Points W (SeparableClosure K)))
    (h : ∃ P, Divisor.IsFixedPoint z P) :
    ConstantsInjective (EllipticFunction.torsorFunctionFieldAction W z) := by
  obtain ⟨P,hP⟩ := h
  exact EllipticFunction.constantHTwo_injective_of_fixedPoint W z P hP

variable {k : Type} [Field k] [CharP k 3] (a b : RatFunc k) (ha : a ≠ 0)

theorem completed_constants_injective (x : shaGroup a b) (v : Place k) :
    ConstantsInjective (completedFunctions a b ha x v) := by
  letI : (shortModel a b).IsElliptic := shortModel_elliptic ha
  have hx : QuotientAddGroup.mk' _ (representative a b x) ∈ shaGroup a b :=
    (representative_spec a b x).symm ▸ x.property
  unfold completedFunctions
  apply constantsInjective_fixed ((shortModel a b).map (inclusion v))
    (Divisor.localPointCocycle a b (representative a b x) v)
  exact (Divisor.mem_sha_iff_local_fixed_point a b (representative a b x)).mp hx v

end
end Fpt.PoonenStoll.HomogeneousSpace
