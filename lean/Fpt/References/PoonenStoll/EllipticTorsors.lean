import Fpt.References.PoonenStoll.OriginTwisted
import Fpt.References.PoonenStoll.OriginLocalisation
import Fpt.References.PoonenStoll.EllipticBrauerData

/-! The global and local rational-function modules for the actual torsor
of a characteristic-three Sha class. Their descent action comes from the chosen point cocycle. -/

namespace Fpt.PoonenStoll.HomogeneousSpace
noncomputable section
open Fpt.CharThree Fpt.Kummer Fpt.EllipticGalois Fpt.CompletedPlace
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
variable {k : Type} [Field k] [CharP k 3] (a b : RatFunc k) (ha : a ≠ 0)

def globalFunctions (x : shaGroup a b) : Brauer.FunctionFieldAction (RatFunc k)
    ((shortModel a b).map (algebraMap (RatFunc k) (SeparableClosure (RatFunc k)))).toAffine.FunctionField := by
  letI : (shortModel a b).IsElliptic := shortModel_elliptic ha
  exact EllipticFunction.torsorFunctionFieldAction (shortModel a b) (representative a b x)

def completedFunctions (x : shaGroup a b) (v : Place k) : Brauer.FunctionFieldAction (FieldAt v)
    (((shortModel a b).map (inclusion v)).map (algebraMap (FieldAt v)
      (SeparableClosure (FieldAt v)))).toAffine.FunctionField := by
  letI : (shortModel a b).IsElliptic := shortModel_elliptic ha
  exact EllipticFunction.torsorFunctionFieldAction ((shortModel a b).map (inclusion v))
    (Divisor.localPointCocycle a b (representative a b x) v)

end
end Fpt.PoonenStoll.HomogeneousSpace
