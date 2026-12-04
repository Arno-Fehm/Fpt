import Fpt.References.MilneConstant.ShaWeilTorsionBaseChange
import Fpt.References.MilneConstant.ShaAlgebraicPicard

/-! The character of a division point of a geometric elliptic point
depends only on its multiple. All possible choices differ by constant torsion. -/
namespace Fpt.MilneConstant.ShaTate
open WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq

variable {k K B : Type*} [Field k] [IsSepClosed k] [Field K] [Field B] [IsSepClosed B]
    [Algebra k K] [Algebra K B] [Algebra k B] [IsScalarTower k K B]
    (W : WeierstrassCurve k) [W.IsElliptic] {N : ℕ} [NeZero N] (hN : (N:k) ≠ 0)
include hN

theorem galois_fixes_geometric_torsion (σ : Gal(B/K)) (t : (W⁄B).toAffine.Point)
    (ht : (N:ℤ) • t = 0) : Point.map (σ.restrictScalars k).toAlgHom t = t := by
  obtain ⟨a, ha⟩ := (torsionBaseChange_bijective (B:=B) W N hN).surjective ⟨t, ht⟩
  have eq := congrArg Subtype.val ha
  change Point.baseChange (W':=W.toAffine) k B (Point.equivBaseChangeSelf _ a.val) = t at eq
  rw [← eq, Point.map_baseChange]

theorem division_difference_independent (p q : (W⁄B).toAffine.Point)
    (equal : (N:ℤ) • p = (N:ℤ) • q) (σ : Gal(B/K)) :
    Point.map (σ.restrictScalars k).toAlgHom p - p =
      Point.map (σ.restrictScalars k).toAlgHom q - q := by
  have h := galois_fixes_geometric_torsion W hN σ (p-q) (by rw [smul_sub, equal, sub_self])
  rw [map_sub] at h
  calc
    _ = (Point.map (σ.restrictScalars k).toAlgHom p - Point.map (σ.restrictScalars k).toAlgHom q) +
        (Point.map (σ.restrictScalars k).toAlgHom q - p) := by abel
    _ = _ := by rw [h]; abel

theorem IsGenericDivision.unique_character (j : W.toAffine.FunctionField →ₐ[k] K)
    {p q : (W⁄B).toAffine.Point} {χ ψ : Gal(B/K) → Submodule.torsionBy ℤ W.toAffine.Point (N:ℤ)}
    (a : IsGenericDivision W (N:ℤ) j p χ) (b : IsGenericDivision W (N:ℤ) j q ψ) : χ = ψ := by
  funext σ
  apply (torsionBaseChange_bijective (B:=B) W N hN).injective
  apply Subtype.ext
  exact (a.2 σ).symm.trans ((division_difference_independent W hN p q (a.1.trans b.1.symm) σ).trans (b.2 σ))

end
end Fpt.MilneConstant.ShaTate
