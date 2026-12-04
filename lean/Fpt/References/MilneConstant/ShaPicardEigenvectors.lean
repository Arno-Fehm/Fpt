import Fpt.References.MilneConstant.ShaProjectivePullbackStability
import Fpt.References.MilneConstant.ShaSplitPicardRealization

/-! Realizing the two columns of the elliptic Tate map separately. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme AddCommGroup
open Fpt.CharThree Fpt.EllipticGalois FunctionField
noncomputable section
set_option quotPrecheck false
attribute [local instance] Classical.decEq
local notation "R" => ℤ_[2]
local notation "T" => tateModule 2

section Pullbacks
variable {k : Type} [Field k] [CharP k 3] [IsAlgClosed k]
variable (C : Scheme.{0}) [C.Over (Spec (.of k))]
attribute [local instance] coordinateStableElliptic
local notation "W" => constantModel k
local notation "V" => T (W).toAffine.Point
local notation "S" => picardPullbackSpan W (projectiveWeierstrassModel W) C

/-- Every integral endomorphism of the elliptic Tate module preserves the
span of geometric pullbacks under precomposition. -/
theorem picardPullbackSpan_comp (L : V →ₗ[R] T (Additive C.Pic)) (hL : L ∈ S)
    (f : V →ₗ[R] V) : L.comp f ∈ S := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) zero_lt_two
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  let i := Units.mk0 a ha0
  let post := LinearMap.compRight R L (M := V)
  have h : Submodule.span R (tateModule.map (ℓ:=2) ''
      (Supersingular.coordinateRingOfEndomorphisms i ha : Set (AddMonoid.End (W).toAffine.Point))) ≤
      (S).comap post := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    exact supersingularEndomorphisms_preserve_pullbacks C i ha hg L hL
  rw [Supersingular.tate_endomorphism_span i ha] at h
  exact h (Submodule.mem_top : f ∈ ⊤)

/-- A Tate map belongs to the pullback span exactly when each of its two
columns occurs as the value at the first basis vector of some element of
that span. The two realizing maps can be chosen independently. -/
theorem picardPullbackSpan_iff_columns (b : Module.Basis (Fin 2) R V)
    (L : V →ₗ[R] T (Additive C.Pic)) :
    L ∈ S ↔ ∀ j, ∃ F ∈ S, F (b 0) = L (b j) := by
  constructor
  · intro h j
    let f := (b.coord 0).smulRight (b j)
    exact ⟨L.comp f,picardPullbackSpan_comp C L h f,by simp [f]⟩
  · intro h
    choose F hF eq using h
    let col (j : Fin 2) := (F j).comp ((b.coord j).smulRight (b 0))
    have decompose : ∑ j, col j = L := by
      apply b.ext
      intro j
      fin_cases j <;> simp [col, Module.Basis.coord_apply, eq]
    rw [← decompose]
    exact Submodule.sum_mem _ (fun j _ => picardPullbackSpan_comp C _ (hF j) _)

end Pullbacks

section Arithmetic
variable (k D : Type) [Field k] [CharP k 3] [Finite k] [Field D] [CharP D 3]
    [Algebra k D] [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
    [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
local notation "κ" => separableClosure k (SeparableClosure D)
local notation "M" => geometricCurveModel k D
local notation "W" => constantModel (κ)
local notation "E" => (W).toAffine.Point
local notation "G" => Additive (M).C.Pic
local notation "A" => GeometricPoints (constantModel D)
attribute [local instance] splitWeilAlgebra splitWeilScalar splitWeilClosed splitWeilChar
  splitWeilElliptic splitWeilDecider splitWeilBase geometricModelOver
local notation "S" => picardPullbackSpan (W) (projectiveWeierstrassModel (W)) (M).C

set_option maxHeartbeats 1300000 in
/-- For the constant curve it suffices to realize individual Jacobian
eigenvectors up to a nonzero multiple. Only evaluations at one primitive
elliptic Tate vector are used, and the denominator may vary with the vector. -/
theorem constantSha_of_picard_eigenvectors
    (b : Module.Basis (Fin 2) R (T (E))) (s : Galois D) (r : ℤ)
    (scalar : ∀ n (P : A), (2:ℤ)^n • P = 0 → s • P = r • P)
    (cyclo : ∀ u : (κ)ˣ, Units.map (geometricConstantRestriction k D s).toRingHom.toMonoidHom u = u^(r*r))
    (realize : ∀ x : T (G), tateModule.map (Pic.mapHom (geometricModelAction k D
        (geometricConstantRestriction k D s)).hom).toAdditive x = r • x →
      ∃ (d : ℕ), ∃ F ∈ S, d ≠ 0 ∧ F (b 0) = (d:R) • x) :
    Subsingleton (T (absoluteSha k (constantModel D))) := by
  apply constantSha_of_eigenmap_pullbacks k D _ s r scalar cyclo
  intro L eig
  choose d F hF hd eq using fun j => realize (L (b j)) (eig (b j))
  let m := ∏ j, d j
  refine ⟨m,Finset.prod_ne_zero_iff.mpr (fun j _ => hd j),?_⟩
  apply (picardPullbackSpan_iff_columns (M).C b _).2
  intro j
  obtain ⟨a,ha⟩ : d j ∣ m := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  refine ⟨(a:R) • F j,Submodule.smul_mem _ _ (hF j),?_⟩
  simp only [LinearMap.smul_apply, eq, smul_smul, ha, Nat.cast_mul, mul_comm (a:R)]

end Arithmetic
end
end Fpt.MilneConstant.ShaTate
