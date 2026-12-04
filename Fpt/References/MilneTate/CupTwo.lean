import Fpt.References.MilneTate.Cup
import Fpt.References.MilneTate.WeilTwo
import Fpt.References.PoonenStoll.BrauerScalars
import Fpt.Section03.General.TwoTorsionTransport

/-! The two-Weil cup product on the project's Kummer presentation of H¹,
and its invariance under coefficient isomorphisms equivariant on two-torsion. -/

namespace Fpt.MilneTate
open Fpt.Kummer Fpt.PoonenStoll.Connecting
noncomputable section

variable {G A B : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
  [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A]
  [DistribMulAction G A] [ContinuousSMul G A]
  [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [IsTopologicalAddGroup B]
  [DistribMulAction G B] [ContinuousSMul G B]

/-- Cup two Kummer classes using the alternating form on the actual
geometric two-torsion subgroup. -/
def twoCup (G A : Type*) [Group G] [TopologicalSpace G] [ContinuousMul G]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A]
    [DistribMulAction G A] [ContinuousSMul G A] [IsAddKleinFour (torsionTwo A)] :
    HOneTwo (coboundary G A) →+ HOneTwo (coboundary G A) →+ hTwo G MuTwo := by
  let e := hOneTwoEquivContinuous G A
  let p := cup11 (weilTwo (torsionTwo A)) (weilTwo_equivariant (G := G))
  exact {
    toFun := fun x => (p (e x)).comp e.toAddMonoidHom
    map_zero' := by ext y; simp [e, p]
    map_add' := fun x x' => AddMonoidHom.ext fun y => by
      change p (e (x+x')) (e y) = p (e x) (e y) + p (e x') (e y)
      rw [map_add,map_add]; rfl }

theorem twoCup_mk [IsAddKleinFour (torsionTwo A)] (z t : torsionTwo (cocycles G A)) :
    twoCup G A (QuotientAddGroup.mk' _ z) (QuotientAddGroup.mk' _ t) =
      QuotientAddGroup.mk' _ (cupCocycle (weilTwo (torsionTwo A)) (weilTwo_equivariant (G := G))
        (torsionCocyclesEquiv G A z) (torsionCocyclesEquiv G A t)) := rfl

/-- Restriction of an ambient additive equivalence to its kernel of doubling. -/
def twoTorsionCongr (e : A ≃+ B) : torsionTwo A ≃+ torsionTwo B where
  toFun x := ⟨e x.val, by change 2 • e x.val = 0; rw [← map_nsmul, show 2 • x.val = 0 from x.property,map_zero]⟩
  invFun x := ⟨e.symm x.val, by change 2 • e.symm x.val = 0; rw [← map_nsmul, show 2 • x.val = 0 from x.property,map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv x := Subtype.ext (e.apply_symm_apply _)
  map_add' x y := Subtype.ext (e.map_add _ _)

theorem twoCup_transport [IsAddKleinFour (torsionTwo A)] [IsAddKleinFour (torsionTwo B)]
    (e : A ≃+ B) (he : EquivariantOnTwo (Γ := G) e) (x y : HOneTwo (coboundary G A)) :
    twoCup G B (transportHOneTwo e he x) (transportHOneTwo e he y) = twoCup G A x y := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  rw [transportHOneTwo_mk, transportHOneTwo_mk, twoCup_mk, twoCup_mk]
  apply congrArg; apply Subtype.ext; apply ContinuousMap.ext; rintro ⟨g,h⟩
  let a := (torsionCocyclesEquiv G A z).val g
  let b := (torsionCocyclesEquiv G A t).val h
  let f := twoTorsionCongr e
  change weilTwo (torsionTwo B) (f a) (g • f b) = weilTwo (torsionTwo A) a (g • b)
  have hgb : f (g • b) = g • f b := Subtype.ext (he g b.val b.property)
  rw [← hgb, weilTwo_preserved]

section Sign
open Fpt.PoonenStoll
variable (K : Type*) [Field K]

/-- The sign inclusion induces the standard coefficient homomorphism
from H² of μ₂ into the cohomological Brauer group. -/
def signToBrauer : hTwo Gal(SeparableClosure K/K) MuTwo →+ Brauer.Group K :=
  mapHTwo (ContinuousMonoidHom.id Gal(SeparableClosure K/K))
    (show MuTwo →+ Brauer.Scalars K from muTwoSign (SeparableClosure K))
    continuous_of_discreteTopology (fun g z => by
      apply Units.ext
      exact (Fpt.MilneLocalEuler.signUnit_map g.toRingHom (Multiplicative.ofAdd z)).symm)

end Sign
end
end Fpt.MilneTate
