import Fpt.References.MilneConstant.MixedTateEigenvectors
import Fpt.References.MilneConstant.MixedTatePointBaseChange

/-! Projecting finite-ground-field morphisms gives actual geometric point maps. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj
open AlgebraicGeometry AddCommGroup
noncomputable section
set_option quotPrecheck false

section PointMaps
variable {c l K : Type} [Field c] [Field l] [Field K]
  [Fintype l] [CharP l 3] [Algebra c l] [Algebra l K] [Algebra c K]
  [IsScalarTower c l K] [IsAlgClosed K] [IsSepClosure l K]
  {X : Over (Spec (.of K))} {J : Over (Spec (.of c))} [CommGrpObj J] [IsAbelianVariety J]
  {Eₗ : Over (Spec (.of l))} [GrpObj Eₗ] [IsAbelianVariety Eₗ]
  {U : Type} [AddCommGroup U]

local notation "a" => Spec.map (CommRingCat.ofHom (algebraMap c l))
local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap l K))
local notation "u" => Spec.map (CommRingCat.ofHom (algebraMap c K))
local notation "Frob" => FiniteField.frobeniusAlgEquivOfAlgebraic l K
local notation "T₂" => tateModule 2
local notation "R" => ℤ_[2]

set_option maxHeartbeats 600000 in
/-- A rational mixed Tate span over the enlarged constants gives a finite integral two-adic sum of actual projected point maps after clearing a denominator. -/
theorem mixedTateArithmeticPointMaps
    (basis : Module.Basis (Fin 2) R (T₂ U)) (r : ℤ)
    (sectionAt : U → (Over.mk (𝟙 (Spec (.of K))) ⟶ X))
    (source : U ≃+ Gp (K := K) Eₗ)
    (sourceMap : (Over.map (b)).obj X ⟶ Eₗ)
    (sourceEvaluation : ∀ P : U, (source P).toMul.left = (sectionAt P).left ≫ sourceMap.left)
    (sourceScalar : ∀ P : U, pointAction Eₗ (Frob) (source P) = r • source P)
    (mixed : RationalMixedSpan (K := K) Eₗ ((Over.pullback (a)).obj J))
    (y : T₂ (Gp (K := K) J))
    (eig : ∀ j, pointAction J ((Frob).restrictScalars c) (y.val j) = r • y.val j) :
    ∃ (d m : ℕ) (f : Fin m → ((Over.map (u)).obj X ⟶ J))
      (φ : Fin m → (U →+ Gp (K := K) J)) (c : Fin m → R),
      d ≠ 0 ∧ (∀ i P, (φ i P).toMul.left = (sectionAt P).left ≫ (f i).left) ∧
      (∑ i, c i • tateModule.map (ℓ := 2) (φ i) (basis 0)) = (d:R) • y := by
  let Jₗ := (Over.pullback (a)).obj J
  let target := geometricPointsConstantExtension (l := l) (K := K) J
  let sourceT := tateModule.congr (ℓ := 2) source
  let targetT := tateModule.congr (ℓ := 2) target
  have sourceTScalar (x : T₂ (Gp (K := K) Eₗ)) :
      tateModule.map (pointAction Eₗ (Frob)) x = r • x := by
    apply Subtype.ext
    funext j
    change pointAction Eₗ (Frob) (x.val j) = r • x.val j
    obtain ⟨P, hP⟩ := source.surjective (x.val j)
    rw [← hP, sourceScalar]
  have targetEigen : tateModule.map (pointAction Jₗ (Frob)) (targetT y) = r • targetT y := by
    apply Subtype.ext
    funext j
    apply target.symm.injective
    change target.symm (pointAction Jₗ (Frob) (target (y.val j))) =
      target.symm (r • target (y.val j))
    rw [geometricPointsConstantExtension_action, map_zsmul, target.symm_apply_apply, eig]
  let coord := (basis.coord 0).comp sourceT.symm.toLinearMap
  have prim : coord (sourceT (basis 0)) = 1 := by simp [coord]
  obtain ⟨d, m, f, hf, c', hd, heval⟩ :=
    finite_realization_of_rational_mixed_span mixed _ coord prim r sourceTScalar _ targetEigen
  have tower : b ≫ a = u := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq c l K]
  let descended (i : Fin m) : (Over.map (u)).obj X ⟶ J :=
    Over.homMk (sourceMap.left ≫ (f i).left ≫ pullback.fst J.hom (a)) (by
      change (sourceMap.left ≫ (f i).left ≫ pullback.fst J.hom (a)) ≫ J.hom = X.hom ≫ u
      have hfOver : (f i).left ≫ pullback.snd J.hom (a) = Eₗ.hom := Over.w (f i)
      have hsOver : sourceMap.left ≫ Eₗ.hom = X.hom ≫ b := Over.w sourceMap
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc (f i).left,
        hfOver, ← Category.assoc sourceMap.left, hsOver, Category.assoc, tower])
  let points (i : Fin m) : U →+ Gp (K := K) J :=
    letI := hf i
    target.symm.toAddMonoidHom.comp ((onGeometricPoints (K := K) (f i)).comp source.toAddMonoidHom)
  refine ⟨d, m, descended, points, c', hd, ?_, ?_⟩
  · intro i P
    let := hf i
    change (target.symm (onGeometricPoints (K := K) (f i) (source P))).toMul.left =
      (sectionAt P).left ≫ (descended i).left
    rw [geometricPointsConstantExtension_left]
    change ((source P).toMul.left ≫ (f i).left) ≫ pullback.fst J.hom (a) =
      (sectionAt P).left ≫ (sourceMap.left ≫ (f i).left ≫ pullback.fst J.hom (a))
    rw [sourceEvaluation]
    simp only [Category.assoc]
  · have eq := congrArg targetT.symm heval
    rw [map_sum, map_smul, LinearEquiv.symm_apply_apply] at eq
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) eq
    rw [map_smul]
    rfl

end PointMaps

end
end Fpt.MilneConstant.TateGraph
