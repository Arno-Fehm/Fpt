import Fpt.References.MilneCasselsTate.ThetaTorsor
import Fpt.References.MilneCasselsTate.ThetaBaseChange

/-! A two-covering with a point after an extension has split theta
obstruction over that extension, for the actual scalar restriction on
absolute Galois cohomology. -/

namespace Fpt.MilneCasselsTate.Theta
open WeierstrassCurve Fpt.CharThree Fpt.Kummer Fpt.MilneTate Fpt.PoonenStoll
open Fpt.PoonenStoll.Connecting Fpt.EllipticGalois
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1300000
attribute [local instance] Classical.decEq

private theorem scalarClass_zero {K : Type} [Field K] [CharP K 3] {a b : K} (ha : a ≠ 0)
    {E : WeierstrassCurve K} (model : E=shortModel a b)
    (z : torsionTwo (cocycles Gal(SeparableClosure K/K) (Points E (SeparableClosure K))))
    (c : twoCocycles Gal(SeparableClosure K/K) (Brauer.Scalars K))
    (given : ∀ (g h : Gal(SeparableClosure K/K)), (c.val (g,h)).toMul.val =
      factor (algebraMap K (SeparableClosure K) a) (z.val.val g) (g • z.val.val h))
    (hx : (QuotientAddGroup.mk' _ z.val : HOne (geometricCoboundary E)) = 0) :
    (QuotientAddGroup.mk' _ c : Brauer.Group K) = 0 := by
  subst E
  letI : (shortModel a b).IsElliptic := shortModel_elliptic ha
  let u := torsionCocyclesEquiv _ _ z
  have eq : c=(geometricFactors (b:=b) ha).obstructionCocycle u := by
    apply Subtype.ext; apply ContinuousMap.ext; rintro ⟨g,h⟩
    exact congrArg Additive.ofMul (Units.ext (given g h))
  rw [eq]
  exact (periodIndexObstruction_mk ha z).symm.trans (periodIndexObstruction_zero_of_forget ha _ hx)

variable {K L : Type} [Field K] [CharP K 3] [Field L] [CharP L 3]
  {a b : K} (ha : a ≠ 0) [(shortModel a b).IsElliptic] (ι : K →+* L)
local notation "E" => shortModel a b
local notation "S" => SeparableClosure K
local notation "T" => SeparableClosure L

theorem periodIndexObstruction_restrict_zero (x : HOneTwo (geometricCoboundary E))
    (hx : (fieldLocalisation E ι).hOne (forget (geometricCoboundary E) x) = 0) :
    Brauer.restriction ι (periodIndexObstruction ha x) = 0 := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  rw [periodIndexObstruction_mk]
  letI := ι.toAlgebra
  letI : Algebra K T := ((algebraMap L T).comp ι).toAlgebra
  letI : IsScalarTower K L T := IsScalarTower.of_algebraMap_eq' rfl
  let j : S →ₐ[K] T := IsSepClosed.lift
  letI := j.toAlgebra
  let m := fieldLocalisation E ι
  let w : torsionTwo (cocycles Gal(T/L) (Points ((E).map ι) T)) := ⟨m.cocycles z.val,by
    change 2 • m.cocycles z.val=0
    rw [← map_nsmul,show 2 • z.val=0 from z.property,map_zero]⟩
  let r := restrictGalois K L S T
  let e := extendPoints E L S T
  let f := geometricFactors (b:=b) ha
  let c := mapTwoCocycles (Brauer.restrictAut j) (Brauer.mapScalars j)
    continuous_of_discreteTopology (Brauer.mapScalars_smul j) (f.obstructionCocycle (torsionCocyclesEquiv _ _ z))
  change (QuotientAddGroup.mk' _ c : Brauer.Group L)=0
  refine scalarClass_zero ((map_ne_zero ι).mpr ha) (shortModel_map ι a b) w c (fun g h => ?_) hx
  change j (factor (algebraMap K S a) (z.val.val (r g)) (r g • z.val.val (r h))) =
    factor (algebraMap L T (ι a)) (e (z.val.val (r g))) (g • e (z.val.val (r h)))
  exact (local_factor E ι a (z.val.val (r g)) (r g • z.val.val (r h))).trans
    (congrArg (factor (algebraMap L T (ι a)) (e (z.val.val (r g)))) (extendPoints_smul E L S T g _))

end
end Fpt.MilneCasselsTate.Theta
