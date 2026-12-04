import Fpt.References.MilneConstant.ThetaPairingPullback
import Fpt.References.MilneConstant.TateThetaAdicPairing

/-! The integral theta pairing of an exterior tensor product is the sum of the factor pairings. -/
namespace Fpt.MilneConstant
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AddCommGroup
open MonoidalCategory CartesianMonoidalCategory MonObj Scheme.Modules
noncomputable section
universe u
variable {k : Type u} [Field k]
variable {X A B : Over (Spec (.of k))} [GrpObj X] [GrpObj A] [GrpObj B]
variable [IsAbelianVariety X] [IsAbelianVariety A] [IsAbelianVariety B]
variable (f : X ⟶ A) (g : X ⟶ B) [IsMonHom f] [IsMonHom g]
variable (L : A.left.Modules) (M : B.left.Modules) [L.IsInvertible] [M.IsInvertible]
set_option quotPrecheck false
local notation "N" => (overPullback f L ⊗ overPullback g M)
local notation "P(" Z ")" => Additive (𝟙_ (Over (Spec (.of k))) ⟶ Z)

theorem thetaPairing_product (m : ℕ) (x y : thetaTorsion X m) :
    thetaPairing (thetaTorsion X m) N m (fun u => u.property) x y =
      thetaPairing (thetaTorsion A m) L m (fun u => u.property)
        (thetaTorsionHom f m x) (thetaTorsionHom f m y) *
      thetaPairing (thetaTorsion B m) M m (fun u => u.property)
        (thetaTorsionHom g m x) (thetaTorsionHom g m y) := by
  exact (thetaPairing_tensor (thetaTorsion X m) (overPullback f L) (overPullback g M)
    m (fun u => u.property) x y).trans
      (congrArg₂ (· * ·) (thetaPairing_pullback f m L x y) (thetaPairing_pullback g m M x y))

/-- A homomorphism of varieties acts on their groups of sections. -/
def thetaSectionMap : P(X) →+ P(A) where
  toFun x := Additive.ofMul (x.toMul ≫ f)
  map_zero' := congrArg Additive.ofMul (MonObj.one_comp f)
  map_add' x y := congrArg Additive.ofMul (MonObj.mul_comp x.toMul y.toMul f)

theorem thetaTatePairing_product
    (hn : Nonempty (overPullback ι[X] N ≅ N))
    (hl : Nonempty (overPullback ι[A] L ≅ L)) (hm : Nonempty (overPullback ι[B] M ≅ M))
    (x y : tateModule 2 P(X)) :
    thetaTatePairing X N hn x y =
      thetaTatePairing A L hl (tateModule.map (thetaSectionMap f) x)
        (tateModule.map (thetaSectionMap f) y) +
      thetaTatePairing B M hm (tateModule.map (thetaSectionMap g) x)
        (tateModule.map (thetaSectionMap g) y) := by
  apply Subtype.ext
  funext n
  apply Additive.toMul.injective
  exact thetaPairing_product f g L M (2^n)
    (thetaAtLevel X n (2^n) rfl (tateLevel 2 x n))
    (thetaAtLevel X n (2^n) rfl (tateLevel 2 y n))
end
end Fpt.MilneConstant
