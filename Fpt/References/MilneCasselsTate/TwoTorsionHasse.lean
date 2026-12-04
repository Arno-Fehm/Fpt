import Fpt.References.MilneCasselsTate.TwoTorsionHasseCore
import Fpt.Section03.General.ChebotarevSelection

/-! Chebotarev supplies the finite-place detection property used by the
elliptic H¹ Hasse principle. -/
namespace Fpt.MilneCasselsTate
open Fpt.Kummer Fpt.CharThree Fpt.CompletedPlace Fpt.EllipticGalois
noncomputable section
attribute [local instance] Classical.decEq
variable {k : Type} [Field k] [Finite k]

theorem rosen_permutationDetection : PermutationDetection k := by
  intro X r openKer g
  obtain ⟨v,_,_⟩ := Fpt.Rosen.detected_prime r openKer g 1 one_ne_zero 0
  let : Algebra (Polynomial k) v.model :=
    ((algebraMap (RatFunc k) v.model).comp (algebraMap (Polynomial k) (RatFunc k))).toAlgebra
  let : IsScalarTower (Polynomial k) (RatFunc k) v.model := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨s,t,hit,_,_⟩ := v.local_representation
  exact ⟨primePlace v.place.irreducible,s,t,hit⟩

variable [CharP k 3] (W : WeierstrassCurve (RatFunc k)) [W.IsElliptic]

theorem twoTorsionHasse (x : HOneTwo (geometricCoboundary W))
    (loc : ∀ ν : FinitePlace k, (fieldLocalisation W (inclusion (some ν : Place k))).hOneTwo x = 0) : x = 0 :=
  twoTorsionHasse_of_detection W rosen_permutationDetection x loc

theorem twoTorsion_eq_of_finite_local_eq (x y : HOneTwo (geometricCoboundary W))
    (he : ∀ ν : FinitePlace k, (fieldLocalisation W (inclusion (some ν : Place k))).hOneTwo x =
      (fieldLocalisation W (inclusion (some ν : Place k))).hOneTwo y) : x = y :=
  twoTorsion_eq_of_finite_local_eq_of_detection W rosen_permutationDetection x y he

end
end Fpt.MilneCasselsTate
