import Fpt.References.MilneConstant.FiniteEtaleGroupMaps
import Fpt.References.MilneConstant.QuotientGeometricPoints
import WeilConjectures.AlgebraicGeometry.AbelianVariety.Torsion

/-! The finite torsion graphs used in Tate's construction are finite
subgroup schemes over the finite ground field. Their represented
quotients have the prescribed translation kernel pair. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
universe u
noncomputable section
variable {k K : Type u} [Field k] [CharP k 3] [Field K] [Algebra k K] [IsSepClosure k K] [IsSepClosed K]
variable (J E : Over (Spec (.of k))) [GrpObj J] [IsAbelianVariety J] [GrpObj E] [IsAbelianVariety E]

theorem product_abelian : IsAbelianVariety (J⊗E) where
  toIsProper := by rw [Over.tensorObj_hom]; infer_instance
  toSmooth := by rw [Over.tensorObj_hom]; infer_instance
  toConnectedSpace := by rw [Over.tensorObj_left]; infer_instance

theorem torsion_two_power_etale (n : ℕ) : IsFiniteEtale (torsionSubgroupScheme J (2^n)).hom := by
  have pos : 0<2^n := pow_pos (by decide) n
  have prime : ¬3∣2^n := fun h => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)
  exact @IsFiniteEtale.mk _ _ _ (isFinite_torsionSubgroupScheme J _ pos) (etale_torsionSubgroupScheme 3 J _ pos prime)

/-- Every equivariant homomorphism on the geometric `2^n`-torsion of two
abelian varieties in characteristic three gives a finite flat quotient of
their product over the ground field itself. The subgroup embedding on
points is precisely the graph of the supplied homomorphism. -/
theorem finite_torsion_graph_quotient (n : ℕ)
    (f : (GPoint (k:=k) (K:=K) ⟶ torsionSubgroupScheme J (2^n)) →*
      (GPoint (k:=k) (K:=K) ⟶ torsionSubgroupScheme E (2^n)))
    (eqv : ∀ σ x, f (geometricBaseAut σ ≫ x)=geometricBaseAut σ ≫ f x) :
    ∃ (i : torsionSubgroupScheme J (2^n) ⟶ J ⊗ E), IsMonHom i ∧ Mono i ∧
      (∀ x, x ≫ i=lift (x ≫ torsionSubgroupScheme.ι J _) (f x ≫ torsionSubgroupScheme.ι E _)) ∧
      ∃ (B : Over (Spec (.of k))) (q : J ⊗ E ⟶ B) (h : (snd (torsionSubgroupScheme J (2^n)) (J⊗E)).left ≫ q.left=(translateBy i).left ≫ q.left),
        IsFinite q.left ∧ Flat q.left ∧ LocallyOfFinitePresentation q.left ∧ Surjective q.left ∧
        IsPullback (snd (torsionSubgroupScheme J (2^n)) (J⊗E)).left (translateBy i).left q.left q.left ∧ Nonempty (IsColimit (Cofork.ofπ q.left h)) := by
  let N := 2^n
  let H := torsionSubgroupScheme J N
  let F := torsionSubgroupScheme E N
  have : IsFiniteEtale H.hom := torsion_two_power_etale J n
  have : IsFiniteEtale F.hom := torsion_two_power_etale E n
  obtain ⟨v,hv,agree⟩ := finiteEtale_realizes_group_map (X:=H) (Y:=F) f eqv
  let i := lift (torsionSubgroupScheme.ι J N) (v ≫ torsionSubgroupScheme.ι E N)
  have : IsMonHom i := by dsimp only [i]; infer_instance
  have : Mono i := by dsimp only [i]; infer_instance
  have : IsAbelianVariety (J⊗E) := product_abelian J E
  refine ⟨i,inferInstance,inferInstance,?_,finite_subgroup_quotient (J⊗E) H i⟩
  intro x
  change x ≫ lift _ _ = _
  rw [comp_lift,←Category.assoc,agree]

end
end Fpt.MilneConstant.TateGraph
