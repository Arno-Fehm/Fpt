import Fpt.References.MilneConstant.ShaExtGeometricKummer
import WeilConjectures.AlgebraicGeometry.Sites.GmPicardPullback

/-! Equivariant geometric Kummer comparison for the Jacobian descended to the field of constants. -/
namespace Fpt.MilneConstant.ShaExt
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj AlgebraicGeometry
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
variable {C : Scheme.{u}} [C.Over (Spec (.of K))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))] [IsProper (C ↘ Spec (.of K))]

omit [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))] in
/-- Naturality of the actual Kummer isomorphism for automorphisms of the geometric curve.
The map on the left pulls back cohomology, and the map on the right pulls back line bundles. -/
theorem kummerLineBundle_pullback (γ : C ⟶ C) (m : ℕ) (hm : (m : K) ≠ 0)
    (z : Sheaf.H (C.rootsOfUnitySheaf m) 1) :
    ((Scheme.kummerTorsionEquiv (X := C) m hm
      (Scheme.rootsOfUnityCohomologyMap γ m 1 z)).1).toMul =
      Scheme.Pic.map γ ((Scheme.kummerTorsionEquiv (X := C) m hm z).1).toMul := by
  let e := Scheme.Pic.toCohomologicalPicardGroupAddEquiv C
  let L := (Scheme.kummerTorsionEquiv (X := C) m hm z).1
  have hL : e L = Sheaf.H.map (C.rootsOfUnitySheafι m) 1 z :=
    e.apply_symm_apply _
  apply Additive.ofMul.injective
  apply e.injective
  change e ((Scheme.kummerTorsionEquiv (X := C) m hm
    (Scheme.rootsOfUnityCohomologyMap γ m 1 z)).1) = e (Additive.ofMul (Scheme.Pic.map γ L.toMul))
  rw [Scheme.coe_kummerTorsionEquiv_apply]
  change e (e.symm _) = _
  rw [e.apply_symm_apply]
  exact (Scheme.map_kernelι_rootsOfUnityCohomologyMap γ m 1 z).trans
    ((congrArg (Scheme.gmCohomologyMap γ 1) hL.symm).trans
      (Scheme.gmCohomologyMap_toCohomologicalPicardGroup γ L.toMul))

/-- A smooth proper geometrically connected curve has a Jacobian over its field of constants
such that all its prime-to-characteristic geometric Kummer groups are equivariantly isomorphic
to the corresponding geometric torsion groups. No rational point on the curve is required. -/
theorem exists_equivariant_geometricKummer
    (ks : Type u) [Field ks] [Algebra k ks] [Algebra ks K] [IsScalarTower k ks K]
    [IsSepClosure k ks] [IsAlgClosure k K] (C₀ : Scheme.{u}) [C₀.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C₀ ↘ Spec (.of k))] [IsProper (C₀ ↘ Spec (.of k))]
    [GeometricallyConnected (C₀ ↘ Spec (.of k))] (p : C ⟶ C₀)
    (hC : IsPullback p (C ↘ Spec (.of K)) (C₀ ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :
    ∃ (J : Over (Spec (.of k))) (_ : CommGrpObj J)
      (r : (picardFunctorDegree (C₀ ↘ Spec (.of k)) 0).obj.RepresentableBy J),
      IsProper J.hom ∧ SmoothOfRelativeDimension (Scheme.arithmeticGenus k C₀) J.hom ∧
      GeometricallyIntegral J.hom ∧ IsPicardZeroMul _ r ∧
      ∃ e : picardZero K C ≃* (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ J),
        ∀ σ : K ≃ₐ[k] K, ∃ γ : C ⟶ C, γ ≫ p = p ∧
          γ ≫ (C ↘ Spec (.of K)) = (C ↘ Spec (.of K)) ≫
            Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) ∧
          ∀ (m : ℕ) (hm : (m : K) ≠ 0) (z : Sheaf.H (C.rootsOfUnitySheaf m) 1),
            ((geometricKummerEquiv e m hm (Scheme.rootsOfUnityCohomologyMap γ m 1 z)).1).toMul =
              specAlgEquivOver σ ≫ ((geometricKummerEquiv e m hm z).1).toMul := by
  obtain ⟨J, iJ, r, hP, hS, hG, hr, _, e, _, hσ⟩ :=
    exists_jacobian_descent k ks K C₀ _ rfl C p hC
  refine ⟨J, iJ, r, hP, hS, hG, hr, e, ?_⟩
  intro σ
  obtain ⟨γ, hγp, hγ, act, hact, he⟩ := hσ σ
  refine ⟨γ, hγp, hγ, fun m hm z => ?_⟩
  let line (t : Sheaf.H (C.rootsOfUnitySheaf m) 1) : picardZero K C :=
    ((torsionEquivDegreeZero (Scheme.picDegreeHom K C) (fun h => hm (by simp [h])))
      (Scheme.kummerTorsionEquiv (X := C) m hm t)).1.toMul
  change e (line (Scheme.rootsOfUnityCohomologyMap γ m 1 z)) = specAlgEquivOver σ ≫ e (line z)
  rw [← he]
  apply congrArg e
  apply Subtype.ext
  exact (kummerLineBundle_pullback γ m hm z).trans (hact (line z)).symm

end
end Fpt.MilneConstant.ShaExt
