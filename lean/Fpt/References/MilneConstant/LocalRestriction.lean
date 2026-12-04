import Fpt.References.MilneConstant.LocalMaps

/-! The local maps represented by prolongations agree with the localization
used to define the manuscript's Sha. A prolongation that fixes a finite
intermediate field factors through restriction to its fixing subgroup. -/
namespace Fpt.MilneConstant
open Fpt.EllipticGalois Fpt.Kummer
noncomputable section
attribute [local instance] Classical.decEq
variable {K L : Type} [Field K] [Field L] (W : WeierstrassCurve K) (ι : K →+* L)

def ofProlongation (j : SeparableClosure K →+* SeparableClosure L)
    (agree : ∀ x, j (algebraMap K (SeparableClosure K) x) = algebraMap L (SeparableClosure L) (ι x)) :
    LocalMap W (W.map ι) := by
  letI := ι.toAlgebra
  letI : Algebra K (SeparableClosure L) := ((algebraMap L (SeparableClosure L)).comp ι).toAlgebra
  have : IsScalarTower K L (SeparableClosure L) := IsScalarTower.of_algebraMap_eq' rfl
  let φ : SeparableClosure K →ₐ[K] SeparableClosure L := ⟨j,agree⟩
  letI := φ.toAlgebra
  exact {
    lift := j
    res := restrictGalois K L (SeparableClosure K) (SeparableClosure L)
    intertwines := restrictGalois_apply K L (SeparableClosure K) (SeparableClosure L)
    points := extendPoints W L (SeparableClosure K) (SeparableClosure L)
    coordinates := fun _ _ h => extendPoints_some W L (SeparableClosure K) (SeparableClosure L) h }

def canonicalLocalMap : LocalMap W (W.map ι) := by
  letI := ι.toAlgebra
  letI : Algebra K (SeparableClosure L) := ((algebraMap L (SeparableClosure L)).comp ι).toAlgebra
  let j : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  exact ofProlongation W ι j.toRingHom (fun x => j.commutes x)

theorem canonicalLocalMap_hOne :
    (canonicalLocalMap W ι).cochains.hOne = (fieldLocalisation W ι).hOne := rfl

theorem canonicalLocalMap_base (x : K) :
    (canonicalLocalMap W ι).lift (algebraMap K (SeparableClosure K) x) =
      algebraMap L (SeparableClosure L) (ι x) := by
  letI := ι.toAlgebra
  letI : Algebra K (SeparableClosure L) := ((algebraMap L (SeparableClosure L)).comp ι).toAlgebra
  exact (IsSepClosed.lift : SeparableClosure K →ₐ[K] SeparableClosure L).commutes x

variable {W} {V : WeierstrassCurve L} (f : LocalMap W V)
  (H : Subgroup (Galois K)) (fixes : ∀ s, f.res s ∈ H)

/-- Local H¹ map for the geometric coefficients restricted to `H`. -/
def subgroupCochains :
    CochainMap (coboundary H (GeometricPoints W)) (geometricCoboundary V) :=
  let r : Galois L →ₜ* H :=
    { toMonoidHom := f.res.toMonoidHom.codRestrict H fixes
      continuous_toFun := f.res.continuous.subtype_mk fixes }
  localisation r f.points continuous_of_discreteTopology f.equivariant

theorem subgroupCochains_restrict (x : HOne (geometricCoboundary W)) :
    (subgroupCochains f H fixes).hOne (restrictHOne H x) = f.cochains.hOne x := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  rfl

end
end Fpt.MilneConstant
