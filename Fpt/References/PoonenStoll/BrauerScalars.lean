import Fpt.Section03.General.Localisation
import Fpt.References.PoonenStoll.ContinuousHTwo
import Mathlib.FieldTheory.Galois.Infinite

/-! The coefficient module for the cohomological Brauer group of a field.
Use nonzero elements of the separable closure with the discrete topology and
the Krull topology on its absolute Galois group. The chosen restriction along
a field embedding agrees with the one used for elliptic points in Fpt. -/

namespace Fpt.PoonenStoll.Brauer
noncomputable section

def Scalars (K : Type*) [Field K] := Additive (SeparableClosure K)ˣ

variable {K : Type*} [Field K]
instance : AddCommGroup (Scalars K) := inferInstanceAs (AddCommGroup (Additive (SeparableClosure K)ˣ))
instance : TopologicalSpace (Scalars K) := ⊥
instance : DiscreteTopology (Scalars K) := ⟨rfl⟩

def conjugate (σ : Gal(SeparableClosure K/K)) : Scalars K →+ Scalars K :=
  (Units.map σ.toRingHom.toMonoidHom).toAdditive

instance : DistribMulAction Gal(SeparableClosure K/K) (Scalars K) where
  smul σ := conjugate σ
  one_smul _ := congrArg Additive.ofMul (Units.ext rfl)
  mul_smul _ _ _ := congrArg Additive.ofMul (Units.ext rfl)
  smul_zero σ := (conjugate σ).map_zero
  smul_add σ := (conjugate σ).map_add

instance : ContinuousSMul Gal(SeparableClosure K/K) (Scalars K) := by
  apply continuousSMul_iff_stabilizer_isOpen.mpr
  intro u
  let x : SeparableClosure K := (Additive.toMul u).val
  convert stabilizer_isOpen_of_isIntegral (K := K) x using 1
  ext σ
  change σ • u = u ↔ σ x = x
  exact ⟨fun h => congrArg (fun w : Scalars K => (Additive.toMul w).val) h,
    fun h => congrArg Additive.ofMul (Units.ext h)⟩

/-- The cohomological Brauer group computed with continuous Galois cochains. -/
abbrev Group (K : Type*) [Field K] := Connecting.hTwo Gal(SeparableClosure K/K) (Scalars K)

section Tower
variable {L : Type*} [Field L] [Algebra K L] [Algebra K (SeparableClosure L)]
  [IsScalarTower K L (SeparableClosure L)] (j : SeparableClosure K →ₐ[K] SeparableClosure L)

/-- Apply an embedding of separable closures to the coefficients of a Brauer cocycle. -/
def mapScalars : Scalars K →+ Scalars L := (Units.map j.toRingHom.toMonoidHom).toAdditive

/-- Restriction to the global separable closure using the same chosen embedding. -/
def restrictAut : Gal(SeparableClosure L/L) →ₜ* Gal(SeparableClosure K/K) := by
  letI := j.toAlgebra
  exact Kummer.restrictGalois K L (SeparableClosure K) (SeparableClosure L)

theorem mapScalars_smul (σ : Gal(SeparableClosure L/L)) (x : Scalars K) :
    mapScalars j (restrictAut j σ • x) = σ • mapScalars j x := by
  let := j.toAlgebra
  apply congrArg Additive.ofMul
  apply Units.ext
  exact Kummer.restrictGalois_apply K L (SeparableClosure K) (SeparableClosure L) σ _

def restrictionWith : Group K →+ Group L :=
  Connecting.mapHTwo (restrictAut j) (mapScalars j) continuous_of_discreteTopology
    (mapScalars_smul j)

end Tower

/-- Restriction for a field embedding using the same separable-closure choice
as the project uses for its local Selmer conditions. -/
def restriction {L : Type*} [Field L] (ι : K →+* L) : Group K →+ Group L := by
  letI := ι.toAlgebra
  letI : Algebra K (SeparableClosure L) := ((algebraMap L (SeparableClosure L)).comp ι).toAlgebra
  letI : IsScalarTower K L (SeparableClosure L) := IsScalarTower.of_algebraMap_eq' rfl
  exact restrictionWith (IsSepClosed.lift : SeparableClosure K →ₐ[K] SeparableClosure L)

end
end Fpt.PoonenStoll.Brauer
