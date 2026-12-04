import Fpt.References.MilneConstant.QuotientTateComparison
import Fpt.References.MilneConstant.TateGraphLattice

/-! Passage from isomorphisms of abelian varieties over the finite field
to the algebraic endomorphisms used in the compact graph argument. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
universe u
noncomputable section
variable {k K : Type u} [Field k] [CharP k 3] [Field K] [Algebra k K] [IsAlgClosed K] [IsSepClosure k K]
variable {J E : Over (Spec (.of k))} [GrpObj J] [IsAbelianVariety J] [GrpObj E] [IsAbelianVariety E]
variable (u : T (Gp (K:=K) J) →ₗ[ℤ_[2]] T (Gp (K:=K) E))

/-- A ground-field isogeny model together with its geometric point
identification in Tate's construction. -/
structure GraphModel (n : ℕ) where
  carrier : Over (Spec (.of k))
  [group : GrpObj carrier]
  [variety : IsAbelianVariety carrier]
  q : J ⊗ E ⟶ carrier
  v : carrier ⟶ J ⊗ E
  [q_isogeny : IsIsogeny q]
  [v_isogeny : IsIsogeny v]
  qv : q ≫ v=(𝟙 (J ⊗ E))^(2^n)
  vq : v ≫ q=(𝟙 carrier)^(2^n)
  points : Q u n ≃+ Gp (K:=K) carrier
  forward_eq (x) : points (forward u n x)=onGeometricPoints q (productGeometricPoints x)
  reverse_eq (x) : onGeometricPoints v (points x)=productGeometricPoints (reverse u n x)
attribute [instance] GraphModel.group GraphModel.variety GraphModel.q_isogeny GraphModel.v_isogeny

theorem exists_models (equivariance : ∀ σ t, u (AddCommGroup.tateModule.map (pointAction J σ) t)=
    AddCommGroup.tateModule.map (pointAction E σ) (u t)) (n : ℕ) : Nonempty (GraphModel u n) := by
  obtain ⟨i,hi,_,act,B,h,hB,q,v,hq,hvmon,hv,f,fl,p,sur,ker⟩ :=
    tate_map_abelian_quotient u equivariance n
  letI : GrpObj B := h
  have : IsAbelianVariety (J⊗E) := product_abelian J E
  obtain ⟨qi,vi,vq⟩ := isogeny_reverse q v (by positivity) hv
  exact ⟨{
    carrier := B
    q := q
    v := v
    qv := hv
    vq := vq
    points := graphQuotientPointsEquiv u n i q act ker
    forward_eq := graphQuotientPointsEquiv_forward u n i q act ker
    reverse_eq := graphQuotientPointsEquiv_reverse u n i q act ker v hv}⟩

/-- Geometric actions of actual ground-field endomorphisms of the product. -/
def algebraicProductEndomorphisms : Set (AddMonoid.End (Gp (K:=K) J × Gp (K:=K) E)) :=
  {g | ∃ (f : J ⊗ E ⟶ J ⊗ E) (hf : IsMonHom f),
    ∀ x, productGeometricPoints (g x)=onGeometricPoints f (productGeometricPoints x)}

theorem models_isomorphic {m n} (M : GraphModel u m) (N : GraphModel u n) (e : M.carrier ≅ N.carrier)
    [IsMonHom e.hom] : ∃ t : Q u m ≃+ Q u n, throughQuotient u t ∈ algebraicProductEndomorphisms := by
  let ge : Gp (K:=K) M.carrier ≃+ Gp (K:=K) N.carrier :=
    AddEquiv.ofBijective (onGeometricPoints e.hom) (by
      constructor
      · intro x y he
        apply Additive.toMul.injective
        exact (cancel_mono e.hom).mp (congrArg Additive.toMul he)
      · intro y; exact ⟨Additive.ofMul (y.toMul ≫ e.inv),by
          apply Additive.toMul.injective
          change (y.toMul ≫ e.inv) ≫ e.hom=y.toMul
          simp⟩)
  let t := (M.points.trans ge).trans N.points.symm
  refine ⟨t,M.q ≫ e.hom ≫ N.v,inferInstance,fun x => ?_⟩
  change productGeometricPoints (reverse u n (t (forward u m x)))=_
  rw [←N.reverse_eq]
  have ht (z) : N.points (t z)=ge (M.points z) := N.points.apply_symm_apply _
  rw [ht,M.forward_eq]
  apply Additive.toMul.injective
  change ((_ ≫ M.q) ≫ e.hom) ≫ N.v=_ ≫ M.q ≫ e.hom ≫ N.v
  simp

end
end Fpt.MilneConstant.TateGraph
