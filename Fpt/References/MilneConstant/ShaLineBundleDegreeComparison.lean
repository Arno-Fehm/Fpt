import Fpt.References.MilneConstant.ShaLineBundleGroupComparison
import TauCeti.AlgebraicGeometry.LineBundle.Degree
import WeilConjectures.AlgebraicGeometry.Curve.Picard

/-! Equality of the Euler-characteristic degrees in the two presentations
of the Picard group of a smooth proper curve over a field. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped AlgebraicGeometry.Scheme.Modules
noncomputable section
variable {k : Type} [Field k] {X : Scheme.{0}} [X.Over (Spec (.of k))]

private theorem scalarHom_eq (M : X.Modules) (s : Γ(X, ⊤)) :
    M.globalSectionsSmul s = M.smulHom s := by
  ext U x
  rfl

private def cohomologyModuleEquiv (M : X.Modules) (n : ℕ) :
    TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M n ≃ₗ[k] M.H n where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := by
    refine (Modules.base_smul_cohomology k X M n a x).trans ?_
    refine (Modules.cohomology_smul M n _ x).trans ?_
    change _ = Modules.H.map (M.smulHom (globalSectionsRingHom k (X:=X) a)) n x
    rw [scalarHom_eq]
    rfl

private theorem cohomology_finrank_eq (M : X.Modules) (n : ℕ) :
    Module.finrank k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M n) = M.finrankH k n :=
  (cohomologyModuleEquiv (k:=k) M n).finrank_eq

variable [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [IsProper (X ↘ Spec (.of k))]

private theorem eulerCharBelow_eq (M : X.Modules) [SheafOfModules.IsQuasicoherent M] :
    Modules.eulerCharBelow k X M 2 = M.eulerChar k := by
  rw [Modules.eulerCharBelow_two, Modules.eulerChar_eq_finrankH_zero_sub_finrankH_one,
    cohomology_finrank_eq, cohomology_finrank_eq]

theorem lineBundleClassToPic_degree (a : TauCeti.AlgebraicGeometry.LineBundleClass X) :
    (X ↘ Spec (.of k)).picDegree (lineBundleClassToPic a) =
      TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree k a := by
  obtain ⟨L,rfl⟩ := TauCeti.AlgebraicGeometry.LineBundleClass.mk_surjective a
  letI : SheafOfModules.IsInvertible L.obj := (lineBundleInvertible_iff _).mp L.property
  letI : Modules.IsInvertible L.obj := Modules.IsInvertible.of_sheafOfModules _
  have : SheafOfModules.IsQuasicoherent L.obj := Modules.IsInvertible.isQuasicoherent _
  have := SheafOfModules.isQuasicoherent_unit (R := X.ringCatSheaf)
  have h : lineBundleClassToPic (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) = Pic.mk L.obj :=
    Pic.ext (lineBundleClassToPic_mk L)
  rw [h,Hom.picDegree_mk,TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk,
    TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_eq_sub_unit,Modules.degree]
  exact congrArg₂ (· - ·) (eulerCharBelow_eq (k:=k) L.obj).symm
    (eulerCharBelow_eq (k:=k) (SheafOfModules.unit X.ringCatSheaf)).symm

end
end Fpt.MilneConstant.ShaTate
