import Fpt.References.MilneConstant.TateThetaScalars

/-! The canonical action of field scalars in the theta-group kernel. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj Scheme.Modules
open scoped commutatorElement

universe u
noncomputable section

variable {k : Type u} [Field k]
variable {X : Scheme.{u}} [X.Over (Spec (.of k))] (L : X.Modules) [L.IsInvertible]

/-- Multiply a line bundle over a field by a nonzero constant scalar. -/
def moduleFieldScalar : kˣ →* Aut L :=
  (scalarModuleAutEquiv L).toMonoidHom.comp (Units.map
    (Scheme.globalSectionsRingHom k (X := X)).toMonoidHom)

@[simp] theorem moduleFieldScalar_hom (c : kˣ) :
    ((moduleFieldScalar L c).asIso.hom) = L.smulHom (Scheme.globalSectionsRingHom k c.val) := rfl

variable {A : Over (Spec (.of k))} [GrpObj A] [IsAbelianVariety A]
variable (H : Subgroup (𝟙_ (Over (Spec (.of k))) ⟶ A))
variable (M : A.left.Modules) [M.IsInvertible]

/-- The theta scalar is identified by its canonical action on the underlying module. -/
theorem thetaScalarsEquiv_moduleAut (c : kˣ) :
    letI : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
    (thetaScalarsEquiv H M c).val.val.2 = (moduleAt A.left).mapAut M (moduleFieldScalar M c) :=
  rfl

/-- On the line bundle, the commutator of two lifts acts by their theta scalar. -/
theorem thetaCommutator_moduleAut (a b : ThetaGroup H M) :
    letI : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
    ⁅a, b⁆.val.2 = (moduleAt A.left).mapAut M (moduleFieldScalar M (thetaCommutator H M a b)) := by
  have h := thetaScalarsEquiv_moduleAut H M (thetaCommutator H M a b)
  unfold thetaCommutator at h
  rw [MulEquiv.apply_symm_apply] at h
  exact h

include H in
set_option maxHeartbeats 800000 in
/-- The field scalar is determined by the corresponding vertical automorphism. -/
theorem moduleFieldScalar_vertical_injective :
    letI : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
    Function.Injective (fun c : kˣ => (moduleAt A.left).mapAut M (moduleFieldScalar M c)) := by
  intro c d h
  apply (thetaScalarsEquiv H M).injective
  apply Subtype.ext
  apply Subtype.ext
  have first (u : kˣ) : (thetaScalarsEquiv H M u).val.val.1 = 1 :=
    (thetaScalarsEquiv H M u).property
  have second := (thetaScalarsEquiv_moduleAut H M c).trans
    (h.trans (thetaScalarsEquiv_moduleAut H M d).symm)
  exact Prod.ext ((first c).trans (first d).symm) second

end
end Fpt.MilneConstant
