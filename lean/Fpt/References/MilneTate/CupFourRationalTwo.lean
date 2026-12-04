import Fpt.References.MilneTate.CupSplitKummerIsotropic
import Fpt.References.MilneTate.CupSplitNormalForm
import Fpt.References.MilneTate.CupVariableChange
import Fpt.References.MilneTate.BrauerKummer

/-! Isotropy of the Kummer image on every characteristic-three elliptic
curve with full rational two-torsion, in arbitrary Weierstrass coordinates. -/

namespace Fpt.MilneTate
open WeierstrassCurve WeierstrassCurve.Affine Fpt.EllipticGalois Fpt.Kummer Fpt.MilneLocalEuler SplitKummer
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [CharP K 3] (E : WeierstrassCurve K) [E.IsElliptic]
local notation "Ks" => SeparableClosure K
local notation "G" => Gal(Ks/K)

theorem card_rational_two_dvd_four : Nat.card (torsionTwo (Points E K)) ∣ 4 := by
  let : IsAddKleinFour (GeometricTwo E) := geometricKlein E
  have size : Nat.card (GeometricTwo E) = 4 := IsAddKleinFour.card_four
  rw [Nat.card_congr (rationalTwoEquivFixed E),← size]
  exact AddSubgroup.card_addSubgroup_dvd_card _

private theorem split_isotropic_of_transport {D : WeierstrassCurve K} [D.IsElliptic]
    (e : Points D Ks ≃+ Points E Ks) (eq : ∀ g : G, ∀ P, e (g • P) = g • e P)
    {r s t : K} (hw : D=model r s t) (rs : r≠s) (rt : r≠t) (st : s≠t)
    {x y : HOneTwo (geometricCoboundary E)} (hx : forget (geometricCoboundary E) x=0)
    (hy : forget (geometricCoboundary E) y=0) : ellipticBrauerCup E x y=0 := by
  have he : EquivariantOnTwo (Γ:=G) e := fun g P _ => eq g P
  let f := transportHOneTwo e he
  obtain ⟨u,rfl⟩ := f.surjective x
  obtain ⟨v,rfl⟩ := f.surjective y
  have hu := (transportHOneTwo_forget_zero_iff e he eq u).mp hx
  have hv := (transportHOneTwo_forget_zero_iff e he eq v).mp hy
  have h := ellipticCup_transport D E e he u v
  exact (congrArg (signToBrauer K) h).trans (split_kummer_isotropic hw rs rt st hu hv)

theorem four_rational_kummer_isotropic (four : Nat.card (torsionTwo (Points E K)) = 4)
    {x y : HOneTwo (geometricCoboundary E)} (hx : forget (geometricCoboundary E) x=0)
    (hy : forget (geometricCoboundary E) y=0) : ellipticCup E x y=0 := by
  let : NeZero (2:K) := ⟨fun h => by have := (CharP.cast_eq_zero_iff K 3 2).mp h; omega⟩
  let : NeZero (2:Ks) := ⟨fun h => by have := (CharP.cast_eq_zero_iff Ks 3 2).mp h; omega⟩
  let : Invertible (2:K) := invertibleOfNonzero (NeZero.ne _)
  let C := E.toCharNeTwoNF
  have orig : Nat.card (torsionTwo E.toAffine.Point)=4 :=
    (card_two_congr (Point.equivOfEq E.map_id)).symm.trans four
  have size := (card_two_congr (Point.addEquivVariableChange E C)).trans orig
  obtain ⟨r,s,t,rs,rt,st,hw⟩ := model_of_four (C • E) size
  apply signToBrauer_injective K
  exact (split_isotropic_of_transport E (D:=C • E) (variablePoints (L:=Ks) E C) (variablePoints_smul (L:=Ks) E C)
    hw rs rt st hx hy).trans (map_zero (signToBrauer K)).symm

end
end Fpt.MilneTate
