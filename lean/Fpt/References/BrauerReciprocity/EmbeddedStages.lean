import Fpt.References.MilneTate.LocalHilbertStageCocycles

/-! Restriction between finite stages on opposite sides of a field
embedding, and its compatibility with restriction of absolute automorphisms. -/
namespace Fpt.BrauerReciprocity
open Fpt.MilneTate.BrauerStage IntermediateField
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K (SeparableClosure L)]
  [IsScalarTower K L (SeparableClosure L)]
  (j : SeparableClosure K →ₐ[K] SeparableClosure L) (E : Stage K) (U : Stage L)
  (inside : E.toIntermediateField.map j ≤ U.toIntermediateField.restrictScalars K)

def embeddedStage : E →ₐ[K] U :=
  (j.comp E.val).codRestrict (U.toIntermediateField.restrictScalars K).toSubalgebra
    (fun x => inside ⟨x.val,x.property,rfl⟩)

def stageRestriction : Gal(U/L) →* Gal(E/K) := by
  let e := embeddedStage j E U inside
  letI : Algebra E U := e.toAlgebra
  letI : IsScalarTower K E U := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  exact (AlgEquiv.restrictNormalHom (F:=K) (K₁:=U) E).comp (AlgEquiv.restrictScalarsHom K)

theorem stageRestriction_apply (s : Gal(U/L)) (x : E) :
    embeddedStage j E U inside (stageRestriction j E U inside s x) =
      s (embeddedStage j E U inside x) := by
  let e := embeddedStage j E U inside
  letI : Algebra E U := e.toAlgebra
  letI : IsScalarTower K E U := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  exact (s.restrictScalars K).restrictNormal_commutes E x

theorem stageRestriction_res (g : Gal(SeparableClosure L/L)) (h : Gal(SeparableClosure K/K))
    (commutes : ∀ x, j (h x) = g (j x)) :
    stageRestriction j E U inside (res U g) = res E h := by
  apply AlgEquiv.ext
  intro x
  apply (embeddedStage j E U inside).injective
  apply U.val.injective
  exact (congrArg U.val (stageRestriction_apply j E U inside (res U g) x)).trans
    ((g.restrictNormal_commutes U _).trans ((commutes _).symm.trans
      (congrArg j (h.restrictNormal_commutes E x)).symm))

end
end Fpt.BrauerReciprocity
