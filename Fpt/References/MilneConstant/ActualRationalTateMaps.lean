import Fpt.References.MilneConstant.ArithmeticTateProduct

/-! Actual ground-field homomorphisms inside dyadic Hom spaces. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.MonObj AlgebraicGeometry AddCommGroup
open scoped TensorProduct
noncomputable section
set_option quotPrecheck false
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {A B C : Over (Spec (.of k))} [GrpObj A] [GrpObj B] [GrpObj C]
  [IsAbelianVariety A] [IsAbelianVariety B] [IsAbelianVariety C]
local notation "Q" => ℚ_[2]
local notation "R" => ℤ_[2]
local notation "V(" X ")" => (Q ⊗[R] T (Gp (K := K) X))
local notation "act(" f ")" => rationalGeometricPointMap (K := K) f

theorem rationalPointMap_comp (f : A ⟶ B) (g : B ⟶ C) [IsMonHom f] [IsMonHom g] :
    act(f ≫ g) = act(g).comp act(f) := by
  unfold rationalGeometricPointMap
  rw [← LinearMap.baseChange_comp]
  apply congrArg (LinearMap.baseChange Q)
  apply LinearMap.ext
  intro t
  apply Subtype.ext
  funext n
  exact congrArg Additive.ofMul (Category.assoc (t.val n).toMul f g).symm

theorem rationalPointMap_id (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A] :
    act(𝟙 A) = LinearMap.id := by
  unfold rationalGeometricPointMap
  refine Eq.trans ?_ (LinearMap.baseChange_id : (LinearMap.id : T (Gp (K := K) A) →ₗ[R] _).baseChange Q = _)
  apply congrArg (LinearMap.baseChange Q)
  apply LinearMap.ext
  intro t
  apply Subtype.ext
  funext n
  exact congrArg Additive.ofMul (Category.comp_id (t.val n).toMul)

theorem rationalPointMap_one : act((1 : A ⟶ B)) = 0 := by
  unfold rationalGeometricPointMap
  refine Eq.trans ?_ (LinearMap.baseChange_zero :
    (0 : T (Gp (K := K) A) →ₗ[R] T (Gp (K := K) B)).baseChange Q = _)
  apply congrArg (LinearMap.baseChange Q)
  apply LinearMap.ext
  intro t
  apply Subtype.ext
  funext n
  exact congrArg Additive.ofMul (MonObj.comp_one (t.val n).toMul)

theorem rationalPointMap_mul (f g : A ⟶ B) [IsMonHom f] [IsMonHom g] :
    act(f*g) = act(f) + act(g) := by
  unfold rationalGeometricPointMap
  rw [← LinearMap.baseChange_add]
  apply congrArg (LinearMap.baseChange Q)
  apply LinearMap.ext
  intro t
  apply Subtype.ext
  funext n
  exact congrArg Additive.ofMul (MonObj.comp_mul (t.val n).toMul f g)

private theorem baseChange_zsmul_identity {D F X : Type*} [CommRing D] [CommRing F] [Algebra D F]
    [AddCommGroup X] [Module D X] (c : ℤ) :
    (c • (LinearMap.id : X →ₗ[D] X)).baseChange F = (c : F) • LinearMap.id := by
  let base := LinearMap.baseChangeHom D F X X
  calc
    _ = c • base LinearMap.id := map_zsmul base c LinearMap.id
    _ = c • (LinearMap.id : (F ⊗[D] X) →ₗ[F] _) := congrArg (c • ·) LinearMap.baseChange_id
    _ = _ := (Int.cast_smul_eq_zsmul F c (LinearMap.id : (F ⊗[D] X) →ₗ[F] _)).symm

theorem rationalPointMap_comp_scalar (h : A ⟶ B) (f : B ⟶ A) [IsMonHom h] [IsMonHom f]
    (c : ℤ) (eq : h ≫ f = (𝟙 A)^c) :
    act(f).comp act(h) = (c : Q) • LinearMap.id := by
  have e : tateModule.map (ℓ := 2) (onGeometricPoints (K := K) (h ≫ f)) =
      c • (LinearMap.id : T (Gp (K := K) A) →ₗ[R] _) := by
    apply LinearMap.ext
    intro t
    apply Subtype.ext
    funext n
    change Additive.ofMul ((t.val n).toMul ≫ (h ≫ f)) = c • t.val n
    apply Additive.toMul.injective
    rw [eq,GrpObj.comp_zpow, Category.comp_id]
    rfl
  rw [← rationalPointMap_comp, rationalGeometricPointMap,e]
  exact baseChange_zsmul_identity (D := ℤ_[2]) (F := ℚ_[2]) (X := T (Gp (K := K) A)) c

/-- This subgroup consists of actual morphisms, so its elements can be
composed geometrically and the nonzero ones admit the elliptic quasi-section. -/
def actualTateMaps (A B : Over (Spec (.of k))) [GrpObj A] [GrpObj B]
    [IsAbelianVariety A] [IsAbelianVariety B] : AddSubgroup (V(A) →ₗ[Q] V(B)) where
  carrier := {u | ∃ (f : A ⟶ B) (_ : IsMonHom f), act(f) = u}
  zero_mem' := ⟨1,inferInstance,rationalPointMap_one⟩
  add_mem' := by
    rintro _ _ ⟨f,_,rfl⟩ ⟨g,_,rfl⟩
    exact ⟨f*g,inferInstance,rationalPointMap_mul f g⟩
  neg_mem' := by
    rintro _ ⟨f,_,rfl⟩
    refine ⟨f⁻¹,inferInstance,eq_neg_of_add_eq_zero_left ?_⟩
    have eq (g : A ⟶ B) [IsMonHom g] (hg : g = 1) : act(g) = 0 := by
      subst g
      exact rationalPointMap_one
    exact (rationalPointMap_mul f⁻¹ f).symm.trans (eq _ (inv_mul_cancel f))

def rationalTateSpan (A B : Over (Spec (.of k))) [GrpObj A] [GrpObj B]
    [IsAbelianVariety A] [IsAbelianVariety B] : Submodule Q (V(A) →ₗ[Q] V(B)) :=
  Submodule.span Q (actualTateMaps (K := K) A B : Set _)

theorem comp_mem_rationalTateSpan {f : V(A) →ₗ[Q] V(B)} {g : V(B) →ₗ[Q] V(C)}
    (hf : f ∈ rationalTateSpan A B) (hg : g ∈ rationalTateSpan B C) :
    g.comp f ∈ rationalTateSpan A C := by
  induction hg using Submodule.span_induction with
  | mem g h =>
    obtain ⟨v,hv,rfl⟩ := h
    induction hf using Submodule.span_induction with
    | mem f h =>
      obtain ⟨u,hu,rfl⟩ := h
      exact Submodule.subset_span ⟨u ≫ v,inferInstance,rationalPointMap_comp u v⟩
    | zero => simp
    | add f g _ _ hf hg => simpa only [LinearMap.comp_add] using (rationalTateSpan A C).add_mem hf hg
    | smul a f _ hf => simpa only [LinearMap.comp_smul] using (rationalTateSpan A C).smul_mem a hf
  | zero => simp
  | add g h _ _ hg hh => simpa only [LinearMap.add_comp] using (rationalTateSpan A C).add_mem hg hh
  | smul a g _ hg => simpa only [LinearMap.smul_comp] using (rationalTateSpan A C).smul_mem a hg

end
end Fpt.MilneConstant.TateGraph
