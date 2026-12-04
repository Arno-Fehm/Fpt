import Fpt.References.MilneConstant.ShaEllipticDualRank
import Fpt.References.MilneConstant.ShaPicardTateJacobian
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.CurveDualTateModule

/-! The integral elliptic-valued monodromy map obtained from arithmetic
étale torsors by the perfect cup–trace pairing. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme AddCommGroup
open AlgebraicGeometry.Scheme.EtaleTorsor AlgebraicGeometry.Scheme.FiniteEtale PreGaloisCategory
universe u v
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [ConnectedSpace C] [GeometricallyIntegral (C ↘ Spec (.of k))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
  (s : Spec (.of k) ⟶ C) (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [∀ P, MulAction G ((fiber s).obj P)] [IsFundamentalGroup (fiber s) G]
  (hn : (2:k) ≠ 0) {A : Type v} [AddCommGroup A]
  (divisible : ∀ (n : ℕ) (y : A), (2:ℤ)^n • y = 0 → ∃ z, (2:ℤ) • z = y)
  (basis : tateModule 2 A ≃ₗ[ℤ_[2]] (Fin 2 → ℤ_[2]))
  (H : torsionDualLimit 2 A →+ sheafHOneLimit C 2)

/-- The two generic elliptic characters, viewed as global étale cohomology
classes, define a linear map from the integral Picard Tate module to the
elliptic Tate module. -/
def ellipticCupTateMap : tateModule 2 (Additive C.Pic) →ₗ[ℤ_[2]] tateModule 2 A :=
  assembleEllipticMap basis (fun i =>
    sheafHOneLimitAddEquivDualTateModule s G hn (H (dualCoordinate divisible basis i)))

/-- Every reduction of the constructed map is given by the actual finite-level
cup–trace pairing. The two displayed characters detect all `2^n`-torsion. -/
theorem ellipticCupTateMap_coord (i : Fin 2) (t : tateModule 2 (Additive C.Pic)) (n : ℕ) :
    (dualCoordinate divisible basis i).1 n
      (tateModule.coordTorsion (ellipticCupTateMap s G hn divisible basis H t) n) =
    sheafHPicTorsionDualAddEquiv s G hn n ((H (dualCoordinate divisible basis i)).1 n)
      (tateModule.coordTorsion t n) := by
  rw [dualCoordinate_apply, ellipticCupTateMap, assembleEllipticMap_coordinate]
  exact toZModPow_sheafHOneLimitAddEquivDualTateModule_apply s G hn _ t n

/-- The resulting map on the geometric points of a representing Jacobian is
integral and uses the degree-zero Picard equivalence. -/
def jacobianEllipticCupTateMap {P : Type*} [CommGroup P] (e : picardZero k C ≃* P) :
    tateModule 2 (Additive P) →ₗ[ℤ_[2]] tateModule 2 A :=
  (ellipticCupTateMap s G hn divisible basis H).comp
    (ShaExt.geometricPicardTateEquiv C e).symm.toLinearMap

end
end Fpt.MilneConstant.ShaTate
