import Fpt.References.MilneConstant.TateFunctionFieldChart
import WeilConjectures.AlgebraicGeometry.Cohomology.Defs
import WeilConjectures.AlgebraicGeometry.Modules.FreeGenerator

/-! Rational coefficients of sections with respect to a chart frame. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TopologicalSpace Scheme.Modules

universe u v

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
variable [X.Over (Spec (.of k))]

theorem nonempty_top_open : Nonempty (⊤ : X.Opens) :=
  ⟨⟨genericPoint X, trivial⟩⟩

/-- Constants mapped into the function field of an integral scheme over a field. -/
def functionFieldConstants : k →+* X.functionField :=
  have : Nonempty (⊤ : X.Opens) := nonempty_top_open
  (X.germToFunctionField ⊤).hom.comp (Scheme.globalSectionsRingHom k (X := X))

/-- Taking the rational coefficient in a frame is linear over the ground field. -/
def rationalSectionCoefficient {L : X.Modules} {U : X.Opens} [Nonempty U]
    {s : Γ(L, U)} (hs : IsFreeGenerator s) :
    letI : Algebra k X.functionField := (functionFieldConstants (k := k) (X := X)).toAlgebra
    L.H 0 →ₗ[k] X.functionField := by
  let : Algebra k X.functionField := (functionFieldConstants (k := k) (X := X)).toAlgebra
  have : Nonempty (⊤ : X.Opens) := nonempty_top_open
  refine
    { toFun := fun x => X.germToFunctionField U
        (hs.coeff (L.presheaf.map (homOfLE le_top).op (H.zeroLinearEquiv L x)))
      map_add' := fun x y => by rw [map_add, map_add, hs.coeff_add, map_add]
      map_smul' := fun c x => ?_ }
  rw [smul_H_eq_globalSectionsRingHom_smul, _root_.map_smul, Scheme.Modules.map_smul,
    hs.coeff_smul_left, map_mul]
  rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  congr 1
  exact congr($(germToFunctionField_restrict (Y := X) U ⊤ (homOfLE le_top))
    (Scheme.globalSectionsRingHom k c))

/-- On an integral scheme covered by frames, a global section is determined by
its rational coefficient in any one of the frames. -/
theorem rationalSectionCoefficient_injective {L : X.Modules} {I : Type v}
    (U : I → X.Opens) (hU : ⨆ i, U i = ⊤)
    (s : ∀ i, Γ(L, U i)) (hs : ∀ i, IsFreeGenerator (s i))
    (i : I) (hne : ∀ j, Nonempty (U i ⊓ U j : X.Opens)) :
    haveI : Nonempty (U i : X.Opens) := ⟨⟨(hne i).some.1, (hne i).some.2.1⟩⟩
    Function.Injective (rationalSectionCoefficient (k := k) (hs i)) := by
  intro x y heq
  letI : Nonempty (U i : X.Opens) := ⟨⟨(hne i).some.1, (hne i).some.2.1⟩⟩
  apply (H.zeroLinearEquiv L).injective
  have hi : L.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op (H.zeroLinearEquiv L x) =
      L.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op (H.zeroLinearEquiv L y) := by
    have h := X.germToFunctionField_injective (U i) (show
        X.germToFunctionField (U i) _ = X.germToFunctionField (U i) _ from heq)
    rw [← (hs i).coeff_smul ((L.presheaf.map (homOfLE le_top).op) (H.zeroLinearEquiv L x)),
      h, (hs i).coeff_smul]
  let F : TopCat.Sheaf Ab X := ⟨L.presheaf, L.isSheaf⟩
  refine F.eq_of_locally_eq' U ⊤ (fun _ => homOfLE le_top) hU.ge _ _ (fun j => ?_)
  let W := U i ⊓ U j
  have : Nonempty W := hne j
  have hj : Function.Injective (L.presheaf.map (homOfLE (inf_le_right : W ≤ U j)).op) := by
    intro a b hab
    have hc := congrArg ((hs j).map (inf_le_right : W ≤ U j)).coeff hab
    rw [(hs j).coeff_map, (hs j).coeff_map] at hc
    have hc' := map_injective_of_isIntegral X (homOfLE (inf_le_right : W ≤ U j)) hc
    rw [← (hs j).coeff_smul a, hc', (hs j).coeff_smul]
  apply hj
  change L.presheaf.map (homOfLE (inf_le_right : W ≤ U j)).op
      (L.presheaf.map (homOfLE le_top).op (H.zeroLinearEquiv L x)) =
    L.presheaf.map (homOfLE (inf_le_right : W ≤ U j)).op
      (L.presheaf.map (homOfLE le_top).op (H.zeroLinearEquiv L y))
  have hi' := congrArg (L.presheaf.map (homOfLE (inf_le_left : W ≤ U i)).op) hi
  simpa only [presheaf_map_homOfLE_map_homOfLE] using hi'

end

end Fpt.MilneConstant
