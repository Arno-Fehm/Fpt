import Fpt.References.MilneConstant.ShaConstantModelComparisonFrobenius
import Fpt.References.MilneConstant.ShaConstantModelComparisonMorphisms

/-! A common finite field of definition for morphisms out of the geometric
curve that occurs in the Tate–Shafarevich realization. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve FunctionField
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k D : Type) [Field k] [Finite k] [Field D] [Algebra k D]
  [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
  [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
local notation "S" => SeparableClosure D
local notation "κ" => separableClosure k S
local notation "c₀" => algebraicClosure k D
local notation "M₀" => arithmeticFullConstantModel k D
local notation "M" => geometricCurveModel k D
local notation "d" => arithmeticModelDescent k D
local instance mapFullConstants : Algebra (c₀) (κ) := fullConstantsAlgebra k D
local instance mapFunctionConstants : Algebra (κ) (geometricConstantExtension k D S) := constantAlgebra (K:=D) (κ)
attribute [local instance] fullConstants_torsionFree fullConstants_isAlgClosure

/-- Every global map in the prescribed family is obtained from the same
finite intermediate field of the full geometric constants. -/
theorem exists_geometricModel_maps_commonFiniteField {ι : Type} [Finite ι] {X : ι → Scheme.{0}}
    (f : ∀ i, X i ⟶ Spec (.of (c₀))) [∀ i, LocallyOfFinitePresentation (f i)]
    (g : ∀ i, (M).C ⟶ X i)
    (overBase : ∀ i, g i ≫ f i = geometricModelProjection k D ≫ (M₀).toBase) :
    ∃ L : IntermediateField (c₀) (κ), Module.Finite (c₀) L ∧
      ∃ (q : ∀ i, pullback (M₀).toBase (Spec.map (CommRingCat.ofHom (algebraMap (c₀) L))) ⟶ X i),
        (∀ i, q i ≫ f i = pullback.fst (M₀).toBase _ ≫ (M₀).toBase) ∧
        ∀ i, (d).baseChange.hom ≫ geometricStageProjection (κ) (M₀).toBase L ≫ q i = g i := by
  let e : (M).C ≅ pullback (M₀).toBase (Spec.map (CommRingCat.ofHom (algebraMap (c₀) (κ)))) := (d).baseChange
  have : Algebra.IsAlgebraic (c₀) (κ) := (fullConstants_isAlgClosure k D).isAlgebraic
  have h (i : ι) : (e.inv ≫ g i) ≫ f i =
      pullback.fst (M₀).toBase (Spec.map (CommRingCat.ofHom (algebraMap (c₀) (κ)))) ≫ (M₀).toBase := by
    rw [Category.assoc,overBase]
    change e.inv ≫ (e.hom ≫ _) ≫ _ = _
    simp <;> rfl
  obtain ⟨L,fin,q,hq,recovers⟩ := exists_morphisms_commonFiniteField (K:=(κ)) (M₀).toBase f (fun i => e.inv ≫ g i) h
  refine ⟨L,fin,q,hq,fun i => ?_⟩
  rw [recovers]
  exact e.hom_inv_id_assoc _

end
end Fpt.MilneConstant.ShaTate
