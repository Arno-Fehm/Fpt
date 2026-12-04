import Fpt.References.MilneTate.LocalHilbertCyclic
import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.UniverseArtin

/-! The invariant on the relative Brauer group of a cyclic extension is
the coordinate of the Artin symbol of its carry coefficient in the
chosen generator. -/
namespace Fpt.MilneTate.BrauerStage
open ClassFieldTheory ClassFieldTower.Cohomology
noncomputable section
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (E : Stage K) [IsCyclic Gal(E/K)]
  (g : Gal(E/K)) (hg : ∀ s : Gal(E/K), s ∈ Subgroup.zpowers g)

private local instance : IsAbelianGalois K E where
  is_comm.comm := (IsCyclic.commGroup (α:=Gal(E/K))).mul_comm

private def artinEquiv : FieldNormQuotient K E ≃ₜ* Gal(E/K) :=
  (LocalClassFieldTheory.Universe.quotientEquiv_existsUnique K E).exists.choose

def cyclicArtinEquiv : Multiplicative (finiteHTwo E) ≃* Gal(E/K) :=
  (cyclicNormEquiv E g hg).symm.trans (artinEquiv E).toMulEquiv

def cyclicInvariant : finiteHTwo E ≃+ ZMod (Nat.card Gal(E/K)) :=
  ((cyclicArtinEquiv E g hg).trans (zmodMulEquivOfGenerator hg rfl).symm).toAdditive

theorem cyclicInvariant_apply (a : Kˣ) :
    cyclicInvariant E g hg (cyclicClassAdd E g hg a) =
      finiteCyclicGeneratorCoordinate g hg (LocalClassFieldTheory.Universe.abelianLocalArtinMap K E a) := by
  let e := cyclicNormEquiv E g hg
  have ha : e (QuotientGroup.mk a) = cyclicClass E g hg a := rfl
  have he := (LocalClassFieldTheory.Universe.quotientEquiv_existsUnique K E).exists.choose_spec a
  change ((zmodMulEquivOfGenerator hg rfl).symm ((artinEquiv E) (e.symm (cyclicClass E g hg a)))).toAdd = _
  rw [← ha,e.symm_apply_apply]
  exact congrArg (finiteCyclicGeneratorCoordinate g hg) he

end
end Fpt.MilneTate.BrauerStage
