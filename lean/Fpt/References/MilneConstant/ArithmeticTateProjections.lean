import Fpt.References.MilneConstant.ArithmeticTatePowerCoordinates
import Fpt.References.MilneConstant.ActualRationalTateMaps

/-! The projection maps used to recover the original Tate subspace are arithmetic. -/
namespace Fpt.MilneConstant.TateGraph

open CategoryTheory AlgebraicGeometry AddCommGroup
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct

noncomputable section
set_option quotPrecheck false
universe u

local notation "R" => ℤ_[2]
local notation "Q" => ℚ_[2]

variable {k K : Type u} [Field k] [CharP k 3] [Field K] [Algebra k K]

local notation "V(" A ")" => (Q ⊗[R] T (Gp (K := K) A))

local instance arithmeticProjectionProductAbelian (X Y : Over (Spec (.of k)))
    [GrpObj X] [GrpObj Y] [IsAbelianVariety X] [IsAbelianVariety Y] :
    IsAbelianVariety (X ⊗ Y) := product_abelian X Y

variable (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]

local instance arithmeticProjectionFourthAbelian : IsAbelianVariety (groundFourth A) :=
  product_abelian (A ⊗ A) (A ⊗ A)

local instance arithmeticProjectionEighthAbelian : IsAbelianVariety (groundEighth A) :=
  product_abelian (groundFourth A) (groundFourth A)

/-- The four ground-field projections of the square of a square, in coordinate order. -/
def fourthSchemeProjection (i : Fin 4) : groundFourth A ⟶ A :=
  ![fst (A ⊗ A) (A ⊗ A) ≫ fst A A, fst (A ⊗ A) (A ⊗ A) ≫ snd A A,
    snd (A ⊗ A) (A ⊗ A) ≫ fst A A, snd (A ⊗ A) (A ⊗ A) ≫ snd A A] i

instance fourthSchemeProjection_isMonHom (i : Fin 4) : IsMonHom (fourthSchemeProjection A i) := by
  fin_cases i
  · exact inferInstanceAs (IsMonHom (fst (A ⊗ A) (A ⊗ A) ≫ fst A A))
  · exact inferInstanceAs (IsMonHom (fst (A ⊗ A) (A ⊗ A) ≫ snd A A))
  · exact inferInstanceAs (IsMonHom (snd (A ⊗ A) (A ⊗ A) ≫ fst A A))
  · exact inferInstanceAs (IsMonHom (snd (A ⊗ A) (A ⊗ A) ≫ snd A A))

set_option maxHeartbeats 2400000 in
theorem fourthSchemeProjection_tate (i : Fin 4) (x : V(groundFourth A)) :
    rationalGeometricPointMap (fourthSchemeProjection A i) x =
      rationalFourthTateEquiv A x i := by
  let e := rationalProductTateEquiv (K := K) (A := A ⊗ A) (B := A ⊗ A)
  let d := rationalProductTateEquiv (K := K) (A := A) (B := A)
  fin_cases i
  · change rationalGeometricPointMap (fst (A ⊗ A) (A ⊗ A) ≫ fst A A) x = (d (e x).1).1
    simp only [d, e, rationalPointMap_comp, LinearMap.comp_apply, rationalProductTateEquiv_fst]
  · change rationalGeometricPointMap (fst (A ⊗ A) (A ⊗ A) ≫ snd A A) x = (d (e x).1).2
    simp only [d, e, rationalPointMap_comp, LinearMap.comp_apply, rationalProductTateEquiv_fst,
      rationalProductTateEquiv_snd]
  · change rationalGeometricPointMap (snd (A ⊗ A) (A ⊗ A) ≫ fst A A) x = (d (e x).2).1
    simp only [d, e, rationalPointMap_comp, LinearMap.comp_apply, rationalProductTateEquiv_fst,
      rationalProductTateEquiv_snd]
  · change rationalGeometricPointMap (snd (A ⊗ A) (A ⊗ A) ≫ snd A A) x = (d (e x).2).2
    simp only [d, e, rationalPointMap_comp, LinearMap.comp_apply, rationalProductTateEquiv_snd]

/-- The four ground-field projections in the first factor of the outer square. -/
def eighthSchemeProjection_left (i : Fin 4) : groundEighth A ⟶ A :=
  fst (groundFourth A) (groundFourth A) ≫ fourthSchemeProjection A i

/-- The four ground-field projections in the second factor of the outer square. -/
def eighthSchemeProjection_right (i : Fin 4) : groundEighth A ⟶ A :=
  snd (groundFourth A) (groundFourth A) ≫ fourthSchemeProjection A i

instance eighthSchemeProjection_left_isMonHom (i : Fin 4) :
    IsMonHom (eighthSchemeProjection_left A i) := by
  unfold eighthSchemeProjection_left
  infer_instance

instance eighthSchemeProjection_right_isMonHom (i : Fin 4) :
    IsMonHom (eighthSchemeProjection_right A i) := by
  unfold eighthSchemeProjection_right
  infer_instance

set_option maxHeartbeats 1800000 in
theorem eighthSchemeProjection_left_tate (i : Fin 4) (x : V(groundEighth A)) :
    rationalGeometricPointMap (eighthSchemeProjection_left A i) x =
      (rationalEighthTateEquiv A x).1 i := by
  change rationalGeometricPointMap (fst (groundFourth A) (groundFourth A) ≫ fourthSchemeProjection A i) x = _
  rw [rationalPointMap_comp, LinearMap.comp_apply, fourthSchemeProjection_tate]
  simp only [rationalEighthTateEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    rationalProductTateEquiv_fst]

set_option maxHeartbeats 1800000 in
theorem eighthSchemeProjection_right_tate (i : Fin 4) (x : V(groundEighth A)) :
    rationalGeometricPointMap (eighthSchemeProjection_right A i) x =
      (rationalEighthTateEquiv A x).2 i := by
  change rationalGeometricPointMap (snd (groundFourth A) (groundFourth A) ≫ fourthSchemeProjection A i) x = _
  rw [rationalPointMap_comp, LinearMap.comp_apply, fourthSchemeProjection_tate]
  simp only [rationalEighthTateEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    rationalProductTateEquiv_snd]

/-- The recovery map as a linear combination of rational Tate maps of scheme projections. -/
def algebraicRecoveryProjection (c : Fin 4 → Q) : V(groundEighth A) →ₗ[Q] V(A) :=
  rationalGeometricPointMap (eighthSchemeProjection_left A 0) +
    ∑ i, c i • rationalGeometricPointMap (eighthSchemeProjection_right A i)

set_option maxHeartbeats 2400000 in
theorem algebraicRecoveryProjection_apply (c : Fin 4 → Q) (x : V(groundEighth A)) :
    algebraicRecoveryProjection A c x =
      (rationalEighthTateEquiv A x).1 0 + ∑ i, c i • (rationalEighthTateEquiv A x).2 i := by
  simp only [algebraicRecoveryProjection, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, eighthSchemeProjection_left_tate, eighthSchemeProjection_right_tate]

set_option maxHeartbeats 2400000 in
/-- A recovery map specified in Tate coordinates is the displayed combination of
actual ground-field projections. -/
theorem recoveryProjection_eq_algebraic
    (p : V(groundEighth A) →ₗ[Q] V(A)) (c : Fin 4 → Q)
    (formula : ∀ x, p x =
      (rationalEighthTateEquiv A x).1 0 + ∑ i, c i • (rationalEighthTateEquiv A x).2 i) :
    p = algebraicRecoveryProjection A c :=
  LinearMap.ext fun x => (formula x).trans (algebraicRecoveryProjection_apply A c x).symm

omit [CharP k 3] in
private theorem actualProjection_mem_span {X Y : Over (Spec (.of k))} [GrpObj X] [GrpObj Y]
    [IsAbelianVariety X] [IsAbelianVariety Y] (f : X ⟶ Y) [IsMonHom f] :
    rationalGeometricPointMap (K := K) f ∈ rationalTateSpan (K := K) X Y :=
  Submodule.subset_span ⟨f, inferInstance, rfl⟩

set_option maxHeartbeats 1200000 in
/-- The recovery projection belongs to the rational span of actual ground-field morphisms. -/
theorem recoveryProjection_mem_rationalTateSpan
    (p : V(groundEighth A) →ₗ[Q] V(A)) (c : Fin 4 → Q)
    (formula : ∀ x, p x =
      (rationalEighthTateEquiv A x).1 0 + ∑ i, c i • (rationalEighthTateEquiv A x).2 i) :
    p ∈ rationalTateSpan (K := K) (groundEighth A) A := by
  rw [recoveryProjection_eq_algebraic A p c formula, algebraicRecoveryProjection]
  let S := rationalTateSpan (K := K) (groundEighth A) A
  refine S.add_mem (actualProjection_mem_span (K := K) (eighthSchemeProjection_left A 0)) ?_
  exact S.sum_mem fun i _ => S.smul_mem (c i)
    (actualProjection_mem_span (K := K) (eighthSchemeProjection_right A i))

end
end Fpt.MilneConstant.TateGraph
