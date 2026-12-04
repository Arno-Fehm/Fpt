import Fpt.References.MilneConstant.QuotientGroupLaw
import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.IsSeparatedComp
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! Quotients by the finite-level graphs in Tate's construction are abelian
varieties over the field of definition, and the forward and reverse maps
are homomorphisms of abelian varieties. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
universe u
noncomputable section
variable {k : Type u} [Field k]
variable {A B : Over (Spec (.of k))} [IsAbelianVariety A]

/-- Properness, smoothness and connectedness descend from the abelian
variety along its finite faithfully flat quotient morphism. -/
theorem isAbelianVariety_quotient (q : A ⟶ B) [IsFinite q.left] [Flat q.left]
    [LocallyOfFinitePresentation q.left] [Surjective q.left] : IsAbelianVariety B := by
  have : Smooth (q.left ≫ B.hom) := by rw [q.w]; infer_instance
  have : IsProper (q.left ≫ B.hom) := by rw [q.w]; infer_instance
  have : Smooth B.hom := Smooth.of_comp_of_flat_of_surjective q.left B.hom
  have : IsSeparated B.hom := IsSeparated.of_comp_of_universallyClosed_of_surjective q.left B.hom
  have : UniversallyClosed B.hom := UniversallyClosed.of_comp_surjective q.left B.hom
  have : IsProper B.hom := ⟨⟩
  have : ConnectedSpace B.left := q.left.surjective.connectedSpace q.left.continuous
  exact ⟨⟩

variable {J E : Over (Spec (.of k))} [GrpObj J] [IsAbelianVariety J] [GrpObj E] [IsAbelianVariety E]
variable {K : Type u} [Field K] [CharP k 3] [Algebra k K] [IsAlgClosed K] [IsSepClosure k K]

/-- At each finite level an equivariant mixed Tate homomorphism gives a
pair of isogenies of actual abelian varieties whose composite is `[2^n]`.
The kernel of the quotient map is the graph of its reduction on torsion. -/
theorem tate_map_abelian_quotient (u : T (Gp (K:=K) J) →ₗ[ℤ_[2]] T (Gp (K:=K) E))
    (equivariance : ∀ σ t, u (AddCommGroup.tateModule.map (pointAction J σ) t)=
      AddCommGroup.tateModule.map (pointAction E σ) (u t)) (n : ℕ) :
    ∃ (i : torsionSubgroupScheme J (2^n) ⟶ J⊗E), IsMonHom i ∧ Mono i ∧
      (∀ t, atLevel J n t ≫ i=lift ((t.1 n).toMul) (((u t).1 n).toMul)) ∧
      ∃ (B : Over (Spec (.of k))) (h : GrpObj B), IsAbelianVariety B ∧
      ∃ (q : J⊗E ⟶ B) (v : B ⟶ J⊗E), IsMonHom q ∧ IsMonHom v ∧
        q ≫ v=(𝟙 (J⊗E))^(2^n) ∧ IsFinite q.left ∧ Flat q.left ∧
        LocallyOfFinitePresentation q.left ∧ Surjective q.left ∧
        IsPullback (snd (torsionSubgroupScheme J (2^n)) (J⊗E)).left (translateBy i).left q.left q.left := by
  obtain ⟨i,hi,mono,act,B,q,v,hv,f,fl,p,sur,ker⟩ := tate_map_scheme_quotient u equivariance n
  have : IsAbelianVariety (J⊗E) := product_abelian J E
  obtain ⟨h,hq⟩ := scheme_quotient_group_law i q ker
  letI : GrpObj B := h
  have : IsAbelianVariety B := isAbelianVariety_quotient q
  have : IsMonHom q := hq
  have hf : IsMonHom (q ≫ v) := by rw [hv]; infer_instance
  have : Flat (q ⊗ₘ q).left := tensor_property (@Flat) q q inferInstance inferInstance
  have : Surjective (q ⊗ₘ q).left := tensor_surjective q q
  have : Epi (q ⊗ₘ q).left := Flat.epi_of_flat_of_surjective _
  have : Epi (q ⊗ₘ q) := Over.epi_of_epi_left _
  have hvmon : IsMonHom v := {
    one_hom := by simpa only [←Category.assoc,IsMonHom.one_hom] using IsMonHom.one_hom (q ≫ v)
    mul_hom := by
      apply (cancel_epi (q ⊗ₘ q)).mp
      rw [←Category.assoc,←IsMonHom.mul_hom q,Category.assoc,IsMonHom.mul_hom (q ≫ v),
        tensorHom_comp_tensorHom_assoc] }
  exact ⟨i,hi,mono,act,B,h,inferInstance,q,v,hq,hvmon,hv,f,fl,p,sur,ker⟩

end
end Fpt.MilneConstant.TateGraph
