import Fpt.References.MilneConstant.JacobianObstruction
import WeilConjectures.AlgebraicGeometry.AbelianVariety.GeometricPoints
import Mathlib.FieldTheory.Finite.Basic

/-! The finite-level criterion on actual abelian varieties over a finite
field. Geometric torsion is finite and divisible by the Weil library's
theorems. Algebraic homomorphisms are the maps of geometric points induced
by group scheme morphisms over the ground field. -/

namespace Fpt.MilneConstant.Variety
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open Fpt.MilneConstant.JacobianTate
noncomputable section
universe u
variable {k : Type u} [Field k]
variable (J E : Over (Spec (.of k))) [GrpObj J] [IsAbelianVariety J] [GrpObj E] [IsAbelianVariety E]

abbrev geometric (J : Over (Spec (.of k))) := Additive (Scheme.specAlgebraicClosure k ⟶ J)

variable {J E} in
/-- The additive map on geometric points induced by a group scheme morphism. -/
def mapPoints (f : J ⟶ E) [IsMonHom f] : geometric J →+ geometric E :=
  (IsMonHom.monoidHom f _).toAdditive

/-- The subgroup consisting of actual ground-field morphisms on geometric points. -/
def algebraic : AddSubgroup (geometric J →+ geometric E) where
  carrier := {g | ∃ (f : J ⟶ E) (hf : IsMonHom f), (letI := hf; mapPoints f) = g}
  zero_mem' := by
    have h : IsMonHom (1 : J ⟶ E) := by change IsMonHom (toUnit J ≫ η[E]); infer_instance
    exact ⟨1,h,AddMonoidHom.ext fun x => congrArg Additive.ofMul (MonObj.comp_one x.toMul)⟩
  add_mem' := by
    rintro g h ⟨f,hf,rfl⟩ ⟨j,hj,rfl⟩
    have hm : IsMonHom (f * j) := by change IsMonHom (lift f j ≫ μ[E]); infer_instance
    exact ⟨f*j,hm,AddMonoidHom.ext fun x => congrArg Additive.ofMul (MonObj.comp_mul x.toMul f j)⟩
  neg_mem' := by
    rintro g ⟨f,hf,rfl⟩
    exact ⟨f⁻¹,inferInstance,AddMonoidHom.ext fun x => congrArg Additive.ofMul (GrpObj.comp_inv x.toMul f)⟩

variable [Fintype k]

/-- Arithmetic Frobenius, acting on the geometric points of the abelian variety. -/
def frobenius (J : Over (Spec (.of k))) [GrpObj J] : geometric J →+ geometric J :=
  (IsAbelianVariety.geometricPointsAddEquiv (A := J)
    (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))).toAddMonoidHom

omit [IsAbelianVariety J] [IsAbelianVariety E] in
variable {J E} in
theorem mapPoints_frobenius (f : J ⟶ E) [IsMonHom f] (x : geometric J) :
    mapPoints f (frobenius J x) = frobenius E (mapPoints f x) := by
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)
  let u := Scheme.specAlgebraicClosureMap σ.toAlgHom
  change Additive.ofMul ((u ≫ x.toMul) ≫ f) = Additive.ofMul (u ≫ x.toMul ≫ f)
  rw [Category.assoc]

variable {J E} in
def restriction (f : J ⟶ E) [IsMonHom f] (n : ℕ) :
    equivariantHom (frobenius J) (frobenius E) n :=
  ⟨(mapPoints f).comp (torsion (geometric J) n).subtype, fun x => mapPoints_frobenius f x.1⟩

set_option maxHeartbeats 600000 in
/-- Over a finite field of characteristic different from two, the rational
Tate homomorphism theorem and the finite-level extension-class sequence
imply the two-adic Tate module of the obstruction group vanishes. -/
theorem subsingleton_tate_of_extension_sequence [Fact (ringChar k ≠ 2)]
    {A : Type*} [AddCommGroup A]
    (span : ∀ u : AddCommGroup.tateModule 2 (geometric J) →ₗ[ℤ_[2]]
        AddCommGroup.tateModule 2 (geometric E),
      (∀ t, u (AddCommGroup.tateModule.map (frobenius J) t) = AddCommGroup.tateModule.map (frobenius E) (u t)) →
      ∃ r : ℕ, (2 : ℤ)^r • u ∈ Submodule.span ℤ_[2]
        (AddCommGroup.tateModule.map (ℓ := 2) '' (algebraic J E : Set (geometric J →+ geometric E))))
    (δ : ∀ n : ℕ, equivariantHom (frobenius J) (frobenius E) n →+ A)
    (cover : ∀ (n : ℕ) (x : torsion A n), ∃ g, δ n g = x.1)
    (next : ∀ n g, δ n (restrict (frobenius J) (frobenius E) (Nat.le_succ n) g) =
      (2 : ℤ) • δ (n+1) g)
    (zero : ∀ (n : ℕ) (f : J ⟶ E) [IsMonHom f], δ n (restriction f n) = 0) :
    Subsingleton (AddCommGroup.tateModule 2 A) := by
  have (n : ℕ) : Finite (torsion (geometric J) n) :=
    IsAbelianVariety.finite_torsionBy_geometricPoints J 2 n
  have (n : ℕ) : Finite (torsion (geometric E) n) :=
    IsAbelianVariety.finite_torsionBy_geometricPoints E 2 n
  apply subsingleton_of_tate_span_up_to_power
    (IsAbelianVariety.exists_zsmul_eq_geometricPoints J 2 (by decide)) _ span δ cover next
  rintro n g h ⟨f,hf,rfl⟩ he
  have hg : g = restriction f n := Subtype.ext (AddMonoidHom.ext he)
  rw [hg]
  exact zero n f

end
end Fpt.MilneConstant.Variety
