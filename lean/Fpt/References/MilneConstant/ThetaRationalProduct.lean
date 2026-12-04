import Fpt.References.MilneConstant.ThetaPairingProduct
import Fpt.References.MilneConstant.ScalarTatePairing

/-! The rational scalar form of a product polarization is an orthogonal sum. -/
namespace Fpt.MilneConstant
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AddCommGroup
open MonoidalCategory CartesianMonoidalCategory MonObj Scheme.Modules
open scoped TensorProduct
universe u
noncomputable section
set_option quotPrecheck false
variable {k : Type u} [Field k]
variable {X A B : Over (Spec (.of k))} [GrpObj X] [GrpObj A] [GrpObj B]
variable (f : X ⟶ A) (g : X ⟶ B) [IsMonHom f] [IsMonHom g]
variable (L : A.left.Modules) (M : B.left.Modules)
local notation "N" => (overPullback f L ⊗ overPullback g M)

private def invPullbackIso (e : overPullback ι[A] L ≅ L) :
    overPullback ι[X] (overPullback f L) ≅ overPullback f L :=
  (pullbackComp ι[X].left f.left).app L ≪≫
    (pullbackCongr (congrArg Over.Hom.left (GrpObj.inv_hom f))).app L ≪≫
    (pullbackComp f.left ι[A].left).symm.app L ≪≫ (Scheme.Modules.pullback f.left).mapIso e

theorem exterior_symmetric (hl : Nonempty (overPullback ι[A] L ≅ L))
    (hm : Nonempty (overPullback ι[B] M ≅ M)) : Nonempty (overPullback ι[X] N ≅ N) :=
  ⟨(nonempty_pullback_tensorObj_iso ι[X].left _ _).some ≪≫
    (invPullbackIso f L hl.some ⊗ᵢ invPullbackIso g M hm.some)⟩

variable [IsAbelianVariety X] [IsAbelianVariety A] [IsAbelianVariety B]
variable [L.IsInvertible] [M.IsInvertible] [CharP k 3] [IsAlgClosed k]
local notation "R" => ℤ_[2]
local notation "Q" => ℚ_[2]
local notation "T(" Z ")" => tateModule 2 (Additive (𝟙_ (Over (Spec (.of k))) ⟶ Z))

theorem scalarThetaForm_product (hl : Nonempty (overPullback ι[A] L ≅ L))
    (hm : Nonempty (overPullback ι[B] M ≅ M)) (x y : Q ⊗[R] T(X)) :
    scalarTateForm (thetaTatePairing X N (exterior_symmetric f g L M hl hm)) x y =
      scalarTateForm (thetaTatePairing A L hl)
        ((tateModule.map (thetaSectionMap f)).baseChange Q x)
        ((tateModule.map (thetaSectionMap f)).baseChange Q y) +
      scalarTateForm (thetaTatePairing B M hm)
        ((tateModule.map (thetaSectionMap g)).baseChange Q x)
        ((tateModule.map (thetaSectionMap g)).baseChange Q y) := by
  obtain ⟨r,s,rfl⟩ := rationalTateModule.exists_eq_inv_pow_tmul x
  obtain ⟨n,t,rfl⟩ := rationalTateModule.exists_eq_inv_pow_tmul y
  simp only [scalarTateForm, LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
    LinearMap.compr₂_apply, thetaTatePairing_product f g L M _ hl hm, map_add, add_smul]
end
end Fpt.MilneConstant
