import Fpt.References.MilneConstant.GeometricTateReduction
import Mathlib.AlgebraicGeometry.EffectiveEpi

/-! The inverse isogeny up to multiplication on Tate's finite graph
quotients is an actual morphism over the ground field. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
universe u
noncomputable section
variable {k : Type u} [Field k]
variable {A H B C : Over (Spec (.of k))} [GrpObj A] [GrpObj H] [GrpObj C]

/-- Every group morphism killing the subgroup descends uniquely through the
represented quotient as a morphism over the ground field. -/
theorem quotient_desc_morphism (i : H ⟶ A) (q : A ⟶ B) [Epi q.left]
    {h : (snd H A).left ≫ q.left=(translateBy i).left ≫ q.left}
    (coeq : IsColimit (Cofork.ofπ q.left h)) (f : A ⟶ C) [IsMonHom f] (kills : i ≫ f=1) :
    ∃! v : B ⟶ C, q ≫ v=f := by
  have eq : snd H A ≫ f=translateBy i ≫ f := by
    rw [translateBy,MonObj.mul_comp,Category.assoc,kills,MonObj.comp_one,_root_.mul_one]
  have eq' : (snd H A).left ≫ f.left=(translateBy i).left ≫ f.left := congrArg (·.left) eq
  let g := coeq.desc (Cofork.ofπ f.left eq')
  have hg : q.left ≫ g=f.left := coeq.fac (Cofork.ofπ f.left eq') WalkingParallelPair.one
  let v : B ⟶ C := Over.homMk g (by apply (cancel_epi q.left).mp; rw [←Category.assoc,hg,Over.w,Over.w])
  refine ⟨v,Over.OverMorphism.ext hg,?_⟩
  intro v' eqv
  apply Over.OverMorphism.ext
  apply (cancel_epi q.left).mp
  exact (congrArg (fun z : A ⟶ C => z.left) eqv).trans hg.symm

variable {J E : Over (Spec (.of k))} [GrpObj J] [IsAbelianVariety J] [GrpObj E] [IsAbelianVariety E]

/-- The inclusion into the product is killed by `[N]` for any subgroup
homomorphism with domain the represented `N`-torsion. -/
theorem torsion_factor_killed (N : ℕ) (i : torsionSubgroupScheme J N ⟶ A) [IsMonHom i] :
    i ≫ (𝟙 A)^N = 1 := by
  have h : (𝟙 (torsionSubgroupScheme J N))^N=1 := by
    apply (cancel_mono (torsionSubgroupScheme.ι J N)).mp
    rw [MonObj.pow_comp,Category.id_comp,MonObj.one_comp,torsionSubgroupScheme.ι_pow]
  rw [MonObj.comp_pow,Category.comp_id]
  have e := congrArg (· ≫ i) h
  simpa only [MonObj.pow_comp,Category.id_comp,MonObj.one_comp] using e

variable {K : Type u} [Field K] [CharP k 3] [Algebra k K] [IsAlgClosed K] [IsSepClosure k K]

/-- Tate's graph quotient and reverse morphism for a genuine Galois-equivariant
Tate homomorphism, with all objects and the factorization defined over `k`. -/
theorem tate_map_scheme_quotient (u : T (Gp (K:=K) J) →ₗ[ℤ_[2]] T (Gp (K:=K) E))
    (equivariance : ∀ σ t, u (AddCommGroup.tateModule.map (pointAction J σ) t)=
      AddCommGroup.tateModule.map (pointAction E σ) (u t)) (n : ℕ) :
    ∃ (i : torsionSubgroupScheme J (2^n) ⟶ J⊗E), IsMonHom i ∧ Mono i ∧
      (∀ t, atLevel J n t ≫ i=lift ((t.1 n).toMul) (((u t).1 n).toMul)) ∧
      ∃ (B : Over (Spec (.of k))) (q : J⊗E ⟶ B) (v : B ⟶ J⊗E),
        q ≫ v=(𝟙 (J⊗E))^(2^n) ∧ IsFinite q.left ∧ Flat q.left ∧
        LocallyOfFinitePresentation q.left ∧ Surjective q.left ∧
        IsPullback (snd (torsionSubgroupScheme J (2^n)) (J⊗E)).left (translateBy i).left q.left q.left := by
  obtain ⟨i,hi,mono,act,B,q,h,f,fl,p,sur,ker,⟨coeq⟩⟩ :=
    finite_torsion_graph_quotient J E n (reduction J E u n) (reduction_equivariant J E u n equivariance)
  obtain ⟨v,hv,_⟩ := quotient_desc_morphism i q coeq ((𝟙 (J⊗E))^(2^n)) (torsion_factor_killed _ i)
  refine ⟨i,hi,mono,fun t => ?_,B,q,v,hv,f,fl,p,sur,ker⟩
  rw [act,reduction_atLevel,atLevel_ι,atLevel_ι]

end
end Fpt.MilneConstant.TateGraph
