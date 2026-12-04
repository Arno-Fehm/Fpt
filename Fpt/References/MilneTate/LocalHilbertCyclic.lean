import Fpt.References.MilneTate.LocalHilbertStageCohomology
import Nyll.GaloisCohomology.Kummer.FiniteCyclicUnitsH2NormCriterion
import Nyll.ClassFieldTheory.Definitions.LocalClassFieldTheory.FieldNormQuotient

/-! The finite cyclic part of the continuous Brauer group is computed by
the field-norm quotient. The equivalence uses the chosen generator in
the cyclic carry cocycle and the ordinary field norm. -/
namespace Fpt.MilneTate.BrauerStage
open Fpt.PoonenStoll ClassFieldTower.Cohomology ClassFieldTheory CategoryTheory
noncomputable section
variable {K : Type} [Field K] (E : Stage K) [IsCyclic Gal(E/K)]
  (g : Gal(E/K)) (hg : ∀ s : Gal(E/K), s ∈ Subgroup.zpowers g)

def cyclicClassAdd : Additive Kˣ →+ finiteHTwo E := by
  letI : CommGroup Gal(E/K) := IsCyclic.commGroup
  let T := Rep.trivial ℤ Gal(E/K) (Additive Kˣ)
  let fixed (a : Additive Kˣ) : LinearMap.ker
      (Rep.applyAsHom T g - 𝟙 T).hom.toLinearMap := by
    exact ⟨a,by change a-a = 0; exact sub_self _⟩
  let carry (a : Additive Kˣ) := finiteCyclicCarryTwoCocycle T g hg (fixed a)
  let C : Additive Kˣ →+ ↥(groupCohomology.cocycles₂ T) := {
    toFun := carry
    map_zero' := by
      apply Subtype.ext; funext p
      change finiteCyclicCarry g hg p.1 p.2 • (0:Additive Kˣ) = 0
      exact nsmul_zero _
    map_add' := fun a b => by
      apply Subtype.ext; funext p
      change finiteCyclicCarry g hg p.1 p.2 • (a+b) =
        finiteCyclicCarry g hg p.1 p.2 • a + finiteCyclicCarry g hg p.1 p.2 • b
      exact nsmul_add _ _ _ }
  exact (finiteGaloisBaseUnitsH2Map K E).hom.toAddMonoidHom.comp
    ((groupCohomology.H2π T).hom.toAddMonoidHom.comp C)

theorem cyclicClassAdd_apply (a : Kˣ) :
    cyclicClassAdd E g hg (Additive.ofMul a) = finiteCyclicBaseUnitH2Class K E g hg a := rfl

def cyclicClass : Kˣ →* Multiplicative (finiteHTwo E) := (cyclicClassAdd E g hg).toMultiplicative

theorem cyclicClass_ker : (cyclicClass E g hg).ker = fieldNormSubgroup K E := by
  ext a
  change finiteCyclicBaseUnitH2Class K E g hg a = 0 ↔
    ∃ b : Eˣ, fieldNormHom K E b = a
  rw [finiteCyclicBaseUnitH2Class_eq_zero_iff_norm]
  constructor
  · rintro ⟨y,hy⟩
    have hn : y ≠ 0 := fun h => a.ne_zero (by simpa [h] using hy.symm)
    exact ⟨Units.mk0 y hn,Units.ext hy⟩
  · rintro ⟨y,hy⟩
    exact ⟨y,congrArg Units.val hy⟩

/-- Every finite cyclic field-unit H² class has a unique norm coset of
representatives, with the generator specifying the carry convention. -/
def cyclicNormEquiv : FieldNormQuotient K E ≃* Multiplicative (finiteHTwo E) :=
  QuotientGroup.liftEquiv (φ:=cyclicClass E g hg) _
    (finiteCyclicBaseUnitH2Class_surjective K E g hg) (cyclicClass_ker E g hg).symm

end
end Fpt.MilneTate.BrauerStage
