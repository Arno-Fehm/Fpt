import Fpt.References.MilneConstant.ArithmeticTatePowerCoordinates

/-! The symmetric ample exterior polarization on a ground-field eightfold product. -/
namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AddCommGroup
open MonoidalCategory MonObj Scheme.Modules
open scoped TensorProduct

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 650000
universe u

local notation "R" => ℤ_[2]
local notation "Q" => ℚ_[2]

variable {k K : Type u} [Field k] [CharP k 3] [Field K] [CharP K 3] [Algebra k K] [IsAlgClosed K]

local notation "β" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "V(" A ")" => (Q ⊗[R] T (Gp (K := K) A))

local instance squareAbelianForPolarization (X : Over (Spec (.of k))) [GrpObj X] [IsAbelianVariety X] :
    IsAbelianVariety (X ⊗ X) := product_abelian X X

variable (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]

/-- The scalar theta form of a symmetric ground-field line bundle in the original Tate space. -/
def groundThetaScalar (L : A.left.Modules) [L.IsInvertible]
    (h : Nonempty (overPullback ι[A] L ≅ L)) : LinearMap.BilinForm Q V(A) :=
  scalarTateForm (geometricThetaPairing A ((Scheme.Modules.pullback (pullback.fst A.hom β)).obj L)
    (nonempty_iso_inv_geometricBaseChange (K := K) A L h))

omit [CharP k 3] in
theorem groundThetaScalar_alt (L : A.left.Modules) [L.IsInvertible]
    (h : Nonempty (overPullback ι[A] L ≅ L)) : (groundThetaScalar (K := K) A L h).IsAlt :=
  scalarTateForm_isAlt _ (geometricThetaPairing_self A _ _)

private theorem groundThetaScalar_square (L : A.left.Modules) [L.IsInvertible]
    (h : Nonempty (overPullback ι[A] L ≅ L)) (x y : V(A ⊗ A)) :
    let e := rationalProductTateEquiv (K := K) (A := A) (B := A)
    let B₀ := groundThetaScalar (K := K) A L h
    groundThetaScalar (K := K) (A ⊗ A) (productPolarization A L)
        (productPolarization_symmetric A L h) x y =
      B₀ (e x).1 (e y).1 + B₀ (e x).2 (e y).2 :=
  scalarGeometricThetaPairing_product (K := K) A L h x y

variable (L : A.left.Modules)
variable (h : Nonempty (overPullback ι[A] L ≅ L))

/-- The fourfold exterior bundle on the ground-field product. -/
abbrev fourthPolarization : (groundFourth A).left.Modules :=
  productPolarization (A ⊗ A) (productPolarization A L)

/-- The eightfold exterior bundle on the ground-field product. -/
abbrev eighthPolarization : (groundEighth A).left.Modules :=
  productPolarization (groundFourth A) (fourthPolarization A L)

omit [CharP k 3] [IsAbelianVariety A] in
include h in
theorem fourthPolarization_symmetric :
    Nonempty (overPullback ι[groundFourth A] (fourthPolarization A L) ≅ fourthPolarization A L) :=
  productPolarization_symmetric _ _ (productPolarization_symmetric A L h)

omit [CharP k 3] [IsAbelianVariety A] in
include h in
theorem eighthPolarization_symmetric :
    Nonempty (overPullback ι[groundEighth A] (eighthPolarization A L) ≅ eighthPolarization A L) :=
  productPolarization_symmetric _ _ (fourthPolarization_symmetric A L h)

omit [CharP k 3] [GrpObj A] [IsAbelianVariety A] in
theorem eighthPolarization_ample (amp : AlgebraicGeometry.IsAmple A.hom L) :
    AlgebraicGeometry.IsAmple (groundEighth A).hom (eighthPolarization A L) :=
  productPolarization_ample _ _ (productPolarization_ample _ _ (productPolarization_ample A L amp))

variable [L.IsInvertible]

local instance fourthProductLineBundle : (fourthPolarization A L).IsInvertible :=
  productPolarization_isInvertible (A ⊗ A) (productPolarization A L)

local instance eighthProductLineBundle : (eighthPolarization A L).IsInvertible :=
  productPolarization_isInvertible (groundFourth A) (fourthPolarization A L)

local notation "B₁" => groundThetaScalar (K := K) A L h

set_option maxHeartbeats 260000 in
set_option linter.defProp false in
private def fourthPolarization_form (x y : V(groundFourth A)) :=
  let e := rationalProductTateEquiv (K := K) (A := A ⊗ A) (B := A ⊗ A)
  let d := rationalProductTateEquiv (K := K) (A := A) (B := A)
  let x₂ := e x
  let y₂ := e y
  let a := d x₂.1
  let b := d x₂.2
  let c := d y₂.1
  let d' := d y₂.2
  have h₀ := groundThetaScalar_square (K := K) (A ⊗ A)
    (productPolarization A L) (productPolarization_symmetric A L h) x y
  have h₁ := groundThetaScalar_square (K := K) A L h x₂.1 y₂.1
  have h₂ := groundThetaScalar_square (K := K) A L h x₂.2 y₂.2
  have h₃ := fourfoldForm_pairPair (V := V(A)) B₁ (a, b) (c, d')
  have hsum := congrArg₂ (fun s t : Q => s + t) h₁ h₂
  have hfour := hsum.trans h₃.symm
  h₀.trans hfour

set_option maxHeartbeats 800000 in
set_option linter.defProp false in
/-- In eight projection coordinates the product form is the sum of the two fourfold forms. -/
def eighthPolarization_form
    (x y : V(((A ⊗ A) ⊗ (A ⊗ A)) ⊗ ((A ⊗ A) ⊗ (A ⊗ A)))) :=
  let e := rationalProductTateEquiv (K := K) (A := (A ⊗ A) ⊗ (A ⊗ A))
    (B := (A ⊗ A) ⊗ (A ⊗ A))
  let x₄ := e x
  let y₄ := e y
  have h₀ := groundThetaScalar_square (K := K) ((A ⊗ A) ⊗ (A ⊗ A))
    (productPolarization (A ⊗ A) (productPolarization A L))
    (productPolarization_symmetric (A ⊗ A) (productPolarization A L)
      (productPolarization_symmetric A L h)) x y
  have h₁ := fourthPolarization_form (K := K) A L h x₄.1 y₄.1
  have h₂ := fourthPolarization_form (K := K) A L h x₄.2 y₄.2
  have hsum := congrArg₂ (fun s t : Q => s + t) h₁ h₂
  h₀.trans hsum

end
end Fpt.MilneConstant.TateGraph
