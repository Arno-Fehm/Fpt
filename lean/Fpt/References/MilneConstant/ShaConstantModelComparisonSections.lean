import Nyll.SchemeTheory.Morphisms.AlgebraicPointFiniteField
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.GeometricConstantTower
import Mathlib.Data.Fintype.Order

/-! A finite family of points over the geometric function field is defined
over one of the actual finite Galois constant stages in the arithmetic
separable closure. We retain both the descended points and the equalities
recovering the specified points. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FunctionField IntermediateField
noncomputable section
set_option quotPrecheck false
variable (k D S : Type) [Field k] [Finite k] [Field D] [Field S]
  [Algebra k D] [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
  [Algebra k S] [Algebra D S] [IsScalarTower k D S] [IsSepClosed S]
local notation "Δ" => geometricConstantExtension k D S
local notation "B" n => (fullConstantDegreeStage k D S (n : ℕ)).toIntermediateField

/-- Inclusion of a finite constant stage into the geometric function field. -/
def constantStageEmbedding (n : ℕ+) : (B n) →ₐ[D] (Δ) :=
  IntermediateField.inclusion (fun x hx => (mem_geometricConstantExtension_iff k D S x).2 ⟨n,hx⟩)

private theorem finiteFields_commonStage {ι : Type} [Finite ι] (E : ι → IntermediateField D (Δ))
    (finite : ∀ i, Module.Finite D (E i)) :
    ∃ (n : ℕ+) (e : ∀ i, E i →ₐ[D] (B n)), ∀ i,
      (constantStageEmbedding k D S n).comp (e i) = (E i).val := by
  let j i := (Δ).val.comp (E i).val
  have fits (i : ι) : ∃ n : ℕ+, (j i).fieldRange ≤ B n := by
    have : Module.Finite D (E i) := finite i
    have : Module.Finite D (j i).fieldRange :=
      Module.Finite.of_surjective (j i).equivFieldRange.toLinearMap (j i).equivFieldRange.surjective
    apply exists_fullConstantDegreeStage_of_finite k D S
    rintro x ⟨y,rfl⟩
    exact y.val.property
  choose n hn using fits
  obtain ⟨N,hN⟩ := (fullConstantDegreeStage_directed k D S).finite_le n
  let e (i : ι) := (IntermediateField.inclusion ((hn i).trans (hN i))).comp (j i).equivFieldRange.toAlgHom
  exact ⟨N,e, fun i => AlgHom.ext (fun x => rfl)⟩

/-- Simultaneous descent of chosen rational points, allowing the target
scheme to vary with the index. -/
theorem exists_sections_commonConstantStage [Algebra.IsAlgebraic D S] {ι : Type} [Finite ι] {X : ι → Scheme.{0}}
    (f : ∀ i, X i ⟶ Spec (.of D)) [∀ i, LocallyOfFiniteType (f i)] [∀ i, IsSeparated (f i)]
    (p : ∀ i, Spec (.of (Δ)) ⟶ X i)
    (overD : ∀ i, p i ≫ f i = Spec.map (CommRingCat.ofHom (algebraMap D (Δ)))) :
    ∃ (n : ℕ+) (q : ∀ i, Spec (.of (B n)) ⟶ X i),
      (∀ i, q i ≫ f i = Spec.map (CommRingCat.ofHom (algebraMap D (B n)))) ∧
      ∀ i, Spec.map (CommRingCat.ofHom (constantStageEmbedding k D S n).toRingHom) ≫ q i = p i := by
  choose E finite q hq recovers using fun i =>
    exists_finite_intermediateField_point_factorization D (Δ) (f i) (p i) (overD i)
  obtain ⟨n,e,he⟩ := finiteFields_commonStage k D S E finite
  refine ⟨n,fun i => Spec.map (CommRingCat.ofHom (e i).toRingHom) ≫ q i,?_,?_⟩
  · intro i
    rw [Category.assoc,hq,← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext (e i).commutes)
  · intro i
    rw [← Spec.map_comp_assoc,← recovers i]
    congr 2
    exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom (he i))

end
end Fpt.MilneConstant.ShaTate
