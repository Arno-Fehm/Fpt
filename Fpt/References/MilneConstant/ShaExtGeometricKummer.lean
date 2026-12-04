import WeilConjectures.AlgebraicGeometry.Curve.RootsOfUnityTop
import WeilConjectures.Mathlib.Algebra.Module.Torsion.Basic

/-! Geometric Kummer classes on the curve as torsion points of its descended Jacobian. -/
namespace Fpt.MilneConstant.ShaExt
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj AlgebraicGeometry
universe u

section Degree
variable {D : Type*} [CommGroup D] (d : D →* Multiplicative ℤ) {m : ℕ} (hm : m ≠ 0)

include hm

private theorem degree_eq_one_of_torsion {L : Additive D}
    (hL : L ∈ AddSubgroup.torsionBy (Additive D) (m : ℤ)) : d L.toMul = 1 := by
  have h := congrArg d.toAdditive (AddSubgroup.torsionBy.nsmul_iff.mp hL)
  rw [map_nsmul, map_zero] at h
  change d.toAdditive L = 0
  exact (smul_eq_zero.mp h).resolve_left hm

/-- Since the degree takes values in the torsion-free integers, all torsion classes have
degree zero. This uses neither a rational point nor a splitting of the degree map. -/
def torsionEquivDegreeZero :
    AddSubgroup.torsionBy (Additive D) (m : ℤ) ≃+
      AddSubgroup.torsionBy (Additive d.ker) (m : ℤ) where
  toFun x := ⟨Additive.ofMul ⟨x.1.toMul, degree_eq_one_of_torsion d hm x.2⟩, by
    rw [AddSubgroup.torsionBy.nsmul_iff]
    apply (show Function.Injective d.ker.subtype.toAdditive from Subtype.val_injective)
    rw [map_nsmul, map_zero]
    exact AddSubgroup.torsionBy.nsmul_iff.mp x.2⟩
  invFun x := ⟨d.ker.subtype.toAdditive x.1, by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.2,
      map_zero]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

end Degree

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
variable {C : Scheme.{u}} [C.Over (Spec (.of K))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))] [IsProper (C ↘ Spec (.of K))]
variable {J : Over (Spec (.of k))} [CommGrpObj J]

/-- Once the Jacobian has been descended, this is the finite-level realization on geometric
points. The isomorphism `e` it takes is the Picard representation with its actual group law
provided by `AlgebraicGeometry.exists_jacobian_descent`. -/
def geometricKummerEquiv (e : picardZero K C ≃*
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ J)) (m : ℕ) (hm : (m : K) ≠ 0) :
    Sheaf.H (C.rootsOfUnitySheaf m) 1 ≃+ AddSubgroup.torsionBy
      (Additive (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ J)) (m : ℤ) :=
  ((Scheme.kummerTorsionEquiv (X := C) m hm).trans
    (torsionEquivDegreeZero (Scheme.picDegreeHom K C) (fun h => hm (by simp [h])))).trans
    (AddSubgroup.torsionByCongr e.toAdditive _)

end
end Fpt.MilneConstant.ShaExt
