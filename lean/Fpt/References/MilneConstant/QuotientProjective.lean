import Nyll.AlgebraicCurves.Geometry.Schemes.Quotients.QuotientFiniteLocallyFreeEquivalenceRelation
import WeilConjectures.AlgebraicGeometry.AbelianVariety.Projective
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.AffineNeighbourhood
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! Finite locally free equivalence relations on abelian varieties admit
represented quotients. The affine-neighbourhood condition for the quotient
follows from projectivity, including over a finite ground field. -/
namespace Fpt.MilneConstant.TateGraph
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
noncomputable section
variable {k : Type u} [Field k]

theorem finite_relation_affine_neighbourhood (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    {R : Scheme.{u}} (s t : R ⟶ A.left) [IsFinite s] (x : A.left) :
    ∃ U : A.left.Opens, IsAffineOpen U ∧ ∀ r : R, s r=x → t r∈U := by
  obtain ⟨ι,_,j,ij,_⟩ := IsAbelianVariety.exists_isClosedImmersion_projectiveSpace A
  let Z : Set A.left := t '' (s ⁻¹' {x})
  have finite : Z.Finite := (s.finite_preimage_singleton x).image t
  obtain ⟨U,hu,hZ⟩ := exists_isAffineOpen_superset_of_isImmersion j Z finite
  exact ⟨U,hu,fun r h => hZ ⟨r,h,rfl⟩⟩

/-- The projective quotient exists as a scheme over the ground field.
Its map is finite, faithfully flat, and has exactly the proposed relation
as its scheme-theoretic kernel pair. -/
theorem abelian_finite_relation_quotient (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    {R : Scheme.{u}} (s t : R ⟶ A.left)
    [IsFinite s] [Flat s] [LocallyOfFinitePresentation s] [IsFinite t] [Flat t] [LocallyOfFinitePresentation t]
    (same_base : s ≫ A.hom=t ≫ A.hom)
    (mono : ∀ {T : Scheme.{u}} (a b : T ⟶ R), a ≫ s=b ≫ s → a ≫ t=b ≫ t → a=b)
    (rel : ∀ T : Scheme.{u}, Equivalence fun x y : T ⟶ A.left => ∃ a : T ⟶ R, a ≫ s=x ∧ a ≫ t=y) :
    ∃ (B : Over (Spec (.of k))) (q : A ⟶ B) (h : s ≫ q.left=t ≫ q.left),
      IsFinite q.left ∧ Flat q.left ∧ LocallyOfFinitePresentation q.left ∧ Surjective q.left ∧
      IsPullback s t q.left q.left ∧ Nonempty (IsColimit (Cofork.ofπ q.left h)) := by
  obtain ⟨B,q,h,f,fl,p,sur,ker,⟨coeq⟩⟩ := Scheme.exists_quotient_of_finiteLocallyFree_equivalenceRelation
    s t mono rel (finite_relation_affine_neighbourhood A s t)
  let proj := coeq.desc (Cofork.ofπ A.hom same_base)
  have eq : q ≫ proj=A.hom := coeq.fac (Cofork.ofπ A.hom same_base) WalkingParallelPair.one
  exact ⟨Over.mk proj,Over.homMk q eq,h,f,fl,p,sur,ker,⟨coeq⟩⟩

end
end Fpt.MilneConstant.TateGraph
