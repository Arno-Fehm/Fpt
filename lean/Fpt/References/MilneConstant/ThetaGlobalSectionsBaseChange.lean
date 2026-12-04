module

public import WeilConjectures.AlgebraicGeometry.Cohomology.FlatCohomologyComparison
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import WeilConjectures.AlgebraicGeometry.Cohomology.FlatCohomologySeparated
import all WeilConjectures.AlgebraicGeometry.FractionFieldSectionsBaseChange
import Batteries.Tactic.OpenPrivate

/-! The canonical scalar extension map on global sections of a separated scheme. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped AlgebraicGeometry.Scheme.Modules TensorProduct

universe u

open private AlgebraicGeometry.Scheme.Modules.zero_inverseImage
  from WeilConjectures.AlgebraicGeometry.FractionFieldSectionsBaseChange

namespace Fpt.MilneConstant

open Scheme.Modules

/-- The module of global sections with scalars from the base field. -/
noncomputable abbrev globalSectionsOver {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (L : X.Modules) : ModuleCat k :=
  (ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom).obj
    ((SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).obj L)

set_option maxHeartbeats 800000 in
/-- The degree-zero flat base change comparison, normalized on pulled-back
sections. This uses the inverse-image calculation from the fraction-field
comparison. -/
theorem exists_field_globalSections_baseChange
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} [CompactSpace X]
    (f : X ⟶ Spec (.of k)) [IsSeparated f] (L : X.Modules) [L.IsQuasicoherent] :
    ∃ e : K ⊗[k] globalSectionsOver f L ≃ₗ[K]
      globalSectionsOver (baseChangeSnd (S := K) f) (baseChangedModule (S := K) f L),
      ∀ s : Γ(L, ⊤), e (1 ⊗ₜ[k] s) =
        ((pullbackPushforwardAdjunction (baseChangeFst (S := K) f)).unit.app L).app ⊤ s := by
  classical
  let g := baseChangeFst (S := K) f
  let fK := baseChangeSnd (S := K) f
  let N := baseChangedModule (S := K) f L
  let a : HOver f L 0 ≃ₗ[k] globalSectionsOver f L :=
    { H.zeroLinearEquiv L with
      map_smul' := fun c x ↦ (H.zeroLinearEquiv L).map_smul
        (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom c) x }
  let b : HOver fK N 0 ≃ₗ[K] globalSectionsOver fK N :=
    { H.zeroLinearEquiv N with
      map_smul' := fun c x ↦ (H.zeroLinearEquiv N).map_smul
        (((Scheme.ΓSpecIso (.of K)).inv ≫ fK.appTop).hom c) x }
  let t := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K) a.symm
  let c := LinearEquiv.ofBijective (H.baseChange (S := K) f L 0)
    (H.baseChange_bijective_of_isSeparated f L 0)
  refine ⟨t.trans (c.trans b), fun s => ?_⟩
  let s' : globalSectionsOver f L := s
  have ht : t ((1 : K) ⊗ₜ[k] s') = (1 : K) ⊗ₜ[k] a.symm s' :=
    TensorProduct.AlgebraTensorModule.congr_tmul (LinearEquiv.refl K K) a.symm 1 s'
  change b (H.baseChange (S := K) f L 0 (t (1 ⊗ₜ[k] s'))) = _
  refine (congrArg (fun z => b (H.baseChange (S := K) f L 0 z)) ht).trans ?_
  simp only [H.baseChange, extendComparison, TensorProduct.AlgebraTensorModule.lift_tmul,
    LinearMap.coe_mk, AddHom.coe_mk, one_smul]
  change Sheaf.H.equiv₀ _ isTerminalTop
    (Sheaf.H.map (coeff g (baseChangeUnit (S := K) f L)) 0
      (Sheaf.H.mapFunctor (invImage g) (constIso g).symm _ 0 (a.symm s))) = _
  rw [← Sheaf.H.equiv₀_naturality]
  refine (congrArg ((coeff g (baseChangeUnit (S := K) f L)).hom.app (op ⊤))
    (zero_inverseImage g ((SheafOfModules.toSheaf X.ringCatSheaf).obj L) (a.symm s))).trans ?_
  change ((coeff g (baseChangeUnit (S := K) f L)).hom.app (op ⊤))
    (((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g.base).unit.app
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj L)).hom.app (op ⊤)
        ((H.zeroLinearEquiv L) ((H.zeroLinearEquiv L).symm s))) = _
  rw [LinearEquiv.apply_symm_apply]
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g.base
  let uL := baseChangeUnit (S := K) f L
  let F := (SheafOfModules.toSheaf X.ringCatSheaf).obj L
  let G := (SheafOfModules.toSheaf (baseChangedScheme (S := K) f).ringCatSheaf).obj N
  let cL := (SheafOfModules.toSheaf X.ringCatSheaf).map uL
  have hcoeff : adj.homEquiv F G (coeff g uL) = cL :=
    (adj.homEquiv F G).apply_symm_apply cL
  have hunit := hcoeff.symm.trans (adj.homEquiv_apply F G (coeff g uL))
  exact (ConcreteCategory.congr_hom
    (congrArg (fun q ↦ q.hom.app (op ⊤)) hunit) s).symm

end Fpt.MilneConstant
