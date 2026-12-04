import Fpt.References.MilneConstant.TateThetaScalarActions

/-! Restriction of theta commutators to a subgroup of translations. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj Scheme.Modules
open scoped commutatorElement

universe u
noncomputable section
set_option quotPrecheck false

variable {k : Type u} [Field k]
variable {A : Over (Spec (.of k))} [GrpObj A] [IsAbelianVariety A]
variable {H J : Subgroup (𝟙_ (Over (Spec (.of k))) ⟶ A)}
variable (L : A.left.Modules) [L.IsInvertible]

/-- Inclusion of the lifted translations over a subgroup into the larger theta group. -/
def thetaInclusion (h : H ≤ J) : ThetaGroup H L →* ThetaGroup J L where
  toFun a := ⟨(Subgroup.inclusion h a.val.1, a.val.2), a.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem thetaProjection_inclusion (h : H ≤ J) (a : ThetaGroup H L) :
    thetaProjection J L (thetaInclusion L h a) =
      Subgroup.inclusion h (thetaProjection H L a) := rfl

/-- Inclusion of translation subgroups preserves the scalar commutator. -/
theorem thetaCommutator_inclusion (h : H ≤ J) (a b : ThetaGroup H L) :
    thetaCommutator J L (thetaInclusion L h a) (thetaInclusion L h b) =
      thetaCommutator H L a b := by
  apply moduleFieldScalar_vertical_injective J L
  dsimp only
  rw [← thetaCommutator_moduleAut J L, ← thetaCommutator_moduleAut H L,
    ← map_commutatorElement (thetaInclusion L h)]
  rfl

/-- Restriction of the finite theta pairing agrees with its construction on the subgroup. -/
theorem thetaPairing_inclusion (h : H ≤ J) (m : ℕ) (htH : ∀ x : H, x.val ^ m = 1)
    (htJ : ∀ x : J, x.val ^ m = 1) (x y : H) :
    thetaPairing J L m htJ (Subgroup.inclusion h x) (Subgroup.inclusion h y) =
      thetaPairing H L m htH x y := by
  obtain ⟨a, rfl⟩ := thetaProjection_surjective H L m htH x
  obtain ⟨b, rfl⟩ := thetaProjection_surjective H L m htH y
  rw [← thetaProjection_inclusion (L.tensorPow m) h,
    ← thetaProjection_inclusion (L.tensorPow m) h]
  exact (thetaPairing_projection J L m htJ _ _).trans
    ((thetaCommutator_inclusion (L.tensorPow m) h a b).trans
      (thetaPairing_projection H L m htH a b).symm)

end
end Fpt.MilneConstant
