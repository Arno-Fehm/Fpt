import Fpt.Section03.CharThree.LocalCubicCoordinates
import Fpt.Section03.CharThree.CubicCocycleRepresentatives

/-! The local zero test on the global cubic cocycle is precisely vanishing
of the native cohomological localization for this Weierstrass curve. -/
namespace Fpt.CharThree
noncomputable section
open Fpt.EllipticGalois Fpt.Kummer Fpt.CompletedPlace Fpt.JointImage
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {F L : Type} [Field F] [Field L] [CharP F 3] [CharP L 3] {a t : F}
local notation "S" => SeparableClosure F
local notation "T" => SeparableClosure L
local notation "E" => shortModel (t^2*a) (t^3*a)
local notation "G" => Gal(S/F)
local notation "H" => Gal(T/L)
local notation "U" => GeometricTwoTorsion a t (Polynomial.SplittingField (cubicResolvent a))

theorem local_cubic_principal_iff (j : F →+* L) (ha : a≠0) (ht : t≠0)
    (x : HOneTwo (geometricCoboundary E)) (z : cocycles G (GeometricTwoTorsion a t S))
    (hz : QuotientAddGroup.mk' (coboundary G (GeometricTwoTorsion a t S)).range z=
      hOneTwoEquivContinuous G (Points E S) x) :
    Principal ((cubicRestriction a ha).comp (fieldRestriction j).toMonoidHom)
      (fun w => cubicCocycle ha ht z (fieldRestriction j w)) ↔ (fieldLocalisation E j).hOneTwo x=0 := by
  let e := localCubicEquiv j ha ht
  let b := torsionCocyclesEquiv G (Points E S)
  let p := b.symm z
  let f := fieldLocalisation E j
  let q := QuotientAddGroup.mk' (boundaryTwo (geometricCoboundary E)).range
  have hp : q p=x := by
    apply (hOneTwoEquivContinuous G (Points E S)).injective
    change QuotientAddGroup.mk' _ (b (b.symm z))=_
    rw [b.apply_symm_apply]
    exact hz
  let loc := (localisation (fieldRestriction j) (fieldTwo E j) continuous_of_discreteTopology
    (fieldTwo_equivariant E j)).cocycles z
  let W := WeierstrassCurve.map E j
  let h := hOneTwoEquivContinuous H (Points W T)
  let m := QuotientAddGroup.mk' (coboundary H (torsionTwo (Points W T))).range
  have sq : h (f.hOneTwo x)=m loc := by rw [←hp]; rfl
  have zeroTest : f.hOneTwo x=0 ↔ loc∈(coboundary H (torsionTwo (Points W T))).range := by
    rw [← h.map_eq_zero_iff,sq]
    exact QuotientAddGroup.eq_zero_iff loc
  have value (g : H) : e (cubicCocycle ha ht z (fieldRestriction j g))=loc.val g := by
    change fieldTwo E j ((cubicTorsionEquiv ha ht) ((cubicTorsionEquiv ha ht).symm _))=_
    rw [AddEquiv.apply_symm_apply]
    rfl
  refine Iff.trans ?_ zeroTest.symm
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨e v,Subtype.ext (funext fun g => ?_)⟩
    change g • e v-e v=loc.val g
    have eq : cubicCocycle ha ht z (fieldRestriction j g)=cubicRestriction a ha (fieldRestriction j g) • v-v := hv g
    rw [←value,eq,map_sub,localCubicEquiv_equivariant]
  · rintro ⟨v,hv⟩
    obtain ⟨u,hu⟩ := e.surjective v
    refine ⟨u,fun g => e.injective ?_⟩
    rw [value,map_sub]
    change loc.val g=e ((cubicRestriction a ha (fieldRestriction j g)) • u)-e u
    rw [localCubicEquiv_equivariant,hu]
    exact (congrArg (fun w : cocycles H (torsionTwo (Points W T)) => w.val g) hv).symm

end
end Fpt.CharThree
