import Fpt.References.MilneTate.CupTwo
import Fpt.Section03.General.Localisation

/-! Restriction of the two-Weil cup along a continuous homomorphism
and an injective change of point coordinates. -/

namespace Fpt.MilneTate
open Fpt.Kummer Fpt.PoonenStoll.Connecting
noncomputable section

variable {G H A B : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
  [Group H] [TopologicalSpace H] [ContinuousMul H]
  [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A]
  [DistribMulAction G A] [ContinuousSMul G A]
  [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [IsTopologicalAddGroup B]
  [DistribMulAction H B] [ContinuousSMul H B]

def restrictMuTwo (r : H →ₜ* G) : hTwo G MuTwo →+ hTwo H MuTwo :=
  mapHTwo r (AddMonoidHom.id MuTwo) continuous_id (fun _ _ => rfl)

private def mapTwo {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) :
    torsionTwo X →+ torsionTwo Y :=
  (f.comp (torsionTwo X).subtype).codRestrict _ (fun x => by
    change 2 • f x.val = 0
    rw [← map_nsmul, show 2 • x.val = 0 from x.property,map_zero])

theorem weilTwo_injective {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [IsAddKleinFour X] [IsAddKleinFour Y] (f : X →+ Y) (hf : Function.Injective f) (x y : X) :
    weilTwo Y (f x) (f y) = weilTwo X x y := by
  classical
  change (weilTwo Y (f x) (f y) : ZMod 2) = (weilTwo X x y : ZMod 2)
  simp only [weilTwo_apply, map_eq_zero_iff f hf,hf.eq_iff]
  rfl

theorem twoCup_restrict [IsAddKleinFour (torsionTwo A)] [IsAddKleinFour (torsionTwo B)]
    (r : H →ₜ* G) (f : A →+ B) (hf : Function.Injective f)
    (eqv : ∀ (h : H) (a : A), f (r h • a) = h • f a) (x y : HOneTwo (coboundary G A)) :
    twoCup H B ((localisation r f continuous_of_discreteTopology eqv).hOneTwo x)
      ((localisation r f continuous_of_discreteTopology eqv).hOneTwo y) = restrictMuTwo r (twoCup G A x y) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  let l := localisation r f continuous_of_discreteTopology eqv
  change twoCup H B (QuotientAddGroup.mk' _ (mapTwo l.cocycles z))
    (QuotientAddGroup.mk' _ (mapTwo l.cocycles t)) = restrictMuTwo r _
  rw [twoCup_mk,twoCup_mk]
  unfold restrictMuTwo
  rw [mapHTwo_mk]
  apply congrArg; apply Subtype.ext; apply ContinuousMap.ext; rintro ⟨g,h⟩
  let a := (torsionCocyclesEquiv G A z).val (r g)
  let b := (torsionCocyclesEquiv G A t).val (r h)
  change weilTwo (torsionTwo B) (mapTwo f a) (g • mapTwo f b) = weilTwo (torsionTwo A) a (r g • b)
  have hg : mapTwo f (r g • b) = g • mapTwo f b := Subtype.ext (eqv g b.val)
  rw [← hg]
  exact weilTwo_injective (mapTwo f) (fun u v he => Subtype.ext (hf (congrArg Subtype.val he))) _ _

end
end Fpt.MilneTate
