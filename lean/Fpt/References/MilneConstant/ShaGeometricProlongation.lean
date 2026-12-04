import Fpt.References.MilneConstant.ShaKummerGenericRoot

/-! Embed arithmetic geometric points into the separable closure of the geometric
curve's function field, with agreement on the entire geometric constant extension. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open Fpt.CharThree FunctionField
attribute [local instance] Classical.decEq

variable {k D F : Type} [Field k] [Field D] [Field F] [Algebra k (SeparableClosure D)]
local notation "S" => SeparableClosure D
local notation "Δ" => geometricConstantExtension k D S

/-- Choose the prolongation over the full field of geometric constants. This choice
is valid simultaneously at all prime-power levels and for all scalar coordinates. -/
def geometricCurveMap (e : (Δ) →+* F) :
    LocalMap (constantModel D) ((constantModel D).map (e.comp (algebraMap D (Δ)))) := by
  let : Algebra (Δ) (SeparableClosure F) := ((algebraMap F (SeparableClosure F)).comp e).toAlgebra
  let ι : S →ₐ[Δ] SeparableClosure F := IsSepClosed.lift
  exact ofProlongation (constantModel D) _ ι.toRingHom (fun t => ι.commutes (algebraMap D (Δ) t))

theorem geometricCurveMap_lift (e : (Δ) →+* F) (t : Δ) :
    (geometricCurveMap e).lift t.val = algebraMap F (SeparableClosure F) (e t) := by
  let : Algebra (Δ) (SeparableClosure F) := ((algebraMap F (SeparableClosure F)).comp e).toAlgebra
  exact (IsSepClosed.lift : S →ₐ[Δ] SeparableClosure F).commutes t

end
end Fpt.MilneConstant.ShaTate
