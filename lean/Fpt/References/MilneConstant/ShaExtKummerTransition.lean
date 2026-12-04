import Fpt.References.MilneConstant.ShaExtGeometricKummer
import WeilConjectures.AlgebraicGeometry.Curve.KummerTransition

/-! Compatibility of the descended Jacobian realization with the maps in the Kummer tower. -/
namespace Fpt.MilneConstant.ShaExt
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj AlgebraicGeometry
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
variable {C : Scheme.{u}} [C.Over (Spec (.of K))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))] [IsProper (C ↘ Spec (.of K))]
variable {J : Over (Spec (.of k))} [CommGrpObj J]

/-- At every finite level, raising a root of unity to its `d`-th power on cohomology
corresponds to multiplication by `d` on the geometric points of the same descended Jacobian.
Taking `m = 2^n` and `d = 2` gives the transition used for the two-adic Tate module. -/
theorem geometricKummerEquiv_transition
    (e : picardZero K C ≃* (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ J))
    {m m' : ℕ} (d : ℕ) (h : m * d = m') (hm : (m : K) ≠ 0) (hm' : (m' : K) ≠ 0)
    (x : Sheaf.H (C.rootsOfUnitySheaf m') 1) :
    (geometricKummerEquiv e m hm (Sheaf.H.map (C.rootsOfUnityPowMap d h) 1 x)).1 =
      d • (geometricKummerEquiv e m' hm' x).1 := by
  change e.toAdditive _ = d • e.toAdditive _
  rw [← map_nsmul]
  apply congrArg e.toAdditive
  apply (show Function.Injective (picardZero K C).subtype.toAdditive from Subtype.val_injective)
  rw [map_nsmul]
  exact Scheme.coe_kummerTorsionEquiv_map_rootsOfUnityPowMap d h hm hm' x

end
end Fpt.MilneConstant.ShaExt
