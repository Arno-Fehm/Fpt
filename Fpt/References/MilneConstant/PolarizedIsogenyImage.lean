import Fpt.References.MilneConstant.AlgebraicTateGenerators
import Fpt.References.MilneConstant.PolarizedFiniteModels
import Fpt.References.MilneConstant.PolarizedRationalImage

/-! The finite-model step of Tate's argument for a general invariant subspace. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.MonObj AddCommGroup AlgebraicGeometry
open TatePolarizedLattice
open scoped TensorProduct Pointwise
noncomputable section
universe u
variable {k K : Type u} [Field k] [CharP k 3] [Field K] [Algebra k K]
  [IsAlgClosed K] [IsSepClosure k K]
local notation "R" => ℤ_[2]
local notation "Q₂" => ℚ_[2]
variable (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
set_option quotPrecheck false
local notation "T₀(" X ")" => tateModule 2 (Gp (K := K) X)
local notation "act(" f ")" => tateModule.map (ℓ := 2) (onGeometricPoints (K := K) f)

def algebraicTateSpan : Submodule R (Module.End R T₀(A)) :=
  Submodule.span R {u | ∃ (f : A ⟶ A) (_ : IsMonHom f), u = act(f)}

private def pointsEquiv {B C : Over (Spec (.of k))} [GrpObj B] [GrpObj C]
    (e : B ≅ C) [IsMonHom e.hom] : Gp (K := K) B ≃+ Gp (K := K) C :=
  AddEquiv.ofBijective (onGeometricPoints e.hom) ⟨fun _ _ h =>
    Additive.toMul.injective ((cancel_mono e.hom).mp (congrArg Additive.toMul h)),
    fun y => ⟨Additive.ofMul (y.toMul ≫ e.inv), by
      apply Additive.toMul.injective
      change (y.toMul ≫ e.inv) ≫ e.hom = y.toMul
      simp⟩⟩

/-- Provided the quotient abelian varieties fall into finitely many ground-field
isomorphism classes, an integral combination of actual endomorphisms has
precisely the prescribed rational Tate image. -/
theorem algebraic_image_of_finite_polarized_models (W : Submodule Q₂ (Q₂ ⊗[R] T₀(A)))
    (B : ℕ → Over (Spec (.of k))) [∀ n, GrpObj (B n)] [∀ n, IsAbelianVariety (B n)]
    (q : ∀ n, A ⟶ B n) (v : ∀ n, B n ⟶ A) [∀ n, IsMonHom (q n)] [∀ n, IsMonHom (v n)]
    (dual : ∀ n, v n ≫ q n = (𝟙 (B n))^(2^n))
    (lattice : ∀ n, LinearMap.range act(v n) = congruenceLattice W ((2 : R)^n))
    {I : Type*} [Finite I] (label : ℕ → I)
    (models : ∀ m n, label m = label n → Nonempty (B m ≅ B n)) :
    ∃ f ∈ algebraicTateSpan (K := K) A, LinearMap.range (f.baseChange Q₂) = W := by
  obtain ⟨coord⟩ := geometric_tate_basis (K := K) A
  have : Module.Free R T₀(A) := Module.Free.of_equiv coord.symm
  have : Module.Finite R T₀(A) := Module.Finite.of_surjective coord.symm.toLinearMap coord.symm.surjective
  have hdual (n : ℕ) (x : T₀(B n)) : act(q n) (act(v n) x) = (2 : R)^n • x := by
    rw [show (2 : R)^n = ((2^n : ℕ) : R) by norm_num, Nat.cast_smul_eq_nsmul]
    apply Subtype.ext
    funext j
    apply Additive.toMul.injective
    change ((x.val j).toMul ≫ v n) ≫ q n = (x.val j).toMul ^ (2^n)
    rw [Category.assoc, dual, MonObj.comp_pow, Category.comp_id]
  apply Exists.elim (lattice_image_of_finite_models (integralLattice W) label
    (fun n => T₀(B n)) (fun n => act(q n)) (fun n => act(v n)) hdual
    lattice (algebraicTateSpan (K := K) A) (by
    intro m n h
    obtain ⟨iso⟩ := models m n h
    obtain ⟨e,he⟩ := group_iso_from_scheme_iso iso
    refine ⟨tateModule.congr (ℓ := 2) (pointsEquiv (K := K) e), Submodule.subset_span ?_⟩
    refine ⟨q m ≫ e.hom ≫ v n,inferInstance,LinearMap.ext fun x => ?_⟩
    apply Subtype.ext
    funext j
    apply Additive.toMul.injective
    change (((x.val j).toMul ≫ q m) ≫ e.hom) ≫ v n = (x.val j).toMul ≫ q m ≫ e.hom ≫ v n
    simp))
  rintro f ⟨hf,up,r,lo⟩
  exact ⟨f,hf,range_baseChange_of_lattice_bounds W f r up lo⟩
end
end Fpt.MilneConstant.TateGraph
