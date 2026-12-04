import Fpt.References.MilneConstant.ArithmeticTatePower
import Fpt.References.MilneConstant.RationalThetaGalois
import Fpt.References.MilneConstant.ThetaBaseChangeNondegeneracy

/-! A ground-field polarized eightfold product with a stable Lagrangian recovering a given graph. -/
namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AddCommGroup
open MonoidalCategory MonObj Scheme.Modules
open scoped TensorProduct

noncomputable section
set_option quotPrecheck false
universe u

local notation "R" => ℤ_[2]
local notation "Q" => ℚ_[2]

section Transport

variable {V U : Type u} [AddCommGroup V] [Module Q V] [Module.Finite Q V]
  [AddCommGroup U] [Module Q U]
local notation "P" => Fin 4 → V

/-- A Lagrangian in specified coordinates together with the map recovering its image. -/
structure LagrangianRecovery {Γ : Type u} (e : U ≃ₗ[Q] (P × P))
    (C : LinearMap.BilinForm Q U) (actU : Γ → U →ₗ[Q] U)
    (W : Submodule Q V) (D : Submodule Q U) (p : U →ₗ[Q] V) : Prop where
  projection : ∃ c : Fin 4 → Q, ∀ x, p x = (e x).1 0 + ∑ i, c i • (e x).2 i
  map_eq : D.map p = W
  dimension : Module.finrank Q D = Module.finrank Q P
  half_dimension : 2 * Module.finrank Q D = Module.finrank Q U
  isotropic : ∀ x ∈ D, ∀ y ∈ D, C x y = 0
  orthogonal : C.orthogonal D = D
  stable : ∀ σ x, x ∈ D → actU σ x ∈ D

omit [Module.Finite Q V] in
private theorem eighthForm_nondegenerate (e : U ≃ₗ[Q] (P × P))
    (B : LinearMap.BilinForm Q V) (C : LinearMap.BilinForm Q U)
    (alt : B.IsAlt) (nd : B.Nondegenerate)
    (form : ∀ x y, C x y =
      fourfoldForm B (e x).1 (e y).1 + fourfoldForm B (e x).2 (e y).2) :
    C.Nondegenerate := by
  have left (x : U) (hx : ∀ y, C x y = 0) : x = 0 := by
    have h₁ (i : Fin 4) : (e x).1 i = 0 := by
      apply nd.1
      intro y
      simpa [form, fourfoldForm_apply, Pi.single_apply, apply_ite] using
        hx (e.symm (Pi.single i y, 0))
    have h₂ (i : Fin 4) : (e x).2 i = 0 := by
      apply nd.1
      intro y
      simpa [form, fourfoldForm_apply, Pi.single_apply, apply_ite] using
        hx (e.symm (0, Pi.single i y))
    apply e.injective
    rw [map_zero]
    exact Prod.ext (funext h₁) (funext h₂)
  have altC : C.IsAlt := fun x => by simp [form, fourfoldForm_apply, alt.self_eq_zero]
  exact ⟨left, fun y hy => left y fun x => altC.isRefl _ _ (hy x)⟩

/-- Transport the stable Lagrangian and its projection map to the Tate space of the
actual product. -/
private theorem exists_transportedLagrangian {Γ : Type u}
    (e : U ≃ₗ[Q] (P × P))
    (B : LinearMap.BilinForm Q V) (C : LinearMap.BilinForm Q U)
    (alt : B.IsAlt) (nd : B.Nondegenerate)
    (form : ∀ x y, C x y =
      fourfoldForm B (e x).1 (e y).1 + fourfoldForm B (e x).2 (e y).2)
    (act : Γ → V ≃ₗ[Q] V) (actU : Γ → U →ₗ[Q] U)
    (equivariance : ∀ σ x, e (actU σ x) =
      ((fun i => act σ ((e x).1 i)), fun i => act σ ((e x).2 i)))
    (similitude : ∀ σ, ∃ c : Q, ∀ x y, B (act σ x) (act σ y) = c * B x y)
    (W : Submodule Q V) (stable : ∀ σ x, act σ x ∈ W ↔ x ∈ W) :
    ∃ (D : Submodule Q U) (p : U →ₗ[Q] V), LagrangianRecovery e C actU W D p := by
  obtain ⟨D, p, ⟨c, projections⟩, image, dim, isotropic, invariant⟩ :=
    exists_stable_lagrangian_recovering_by_projections B alt nd W
  let D' := D.comap e.toLinearMap
  have mapD : D'.map e.toLinearMap = D := Submodule.map_comap_eq_of_surjective e.surjective D
  have rankD : Module.finrank Q D' = Module.finrank Q P := by
    have h := (e.submoduleMap D').finrank_eq
    rwa [show D'.map e.toLinearMap = D from mapD, dim] at h
  have half : 2 * Module.finrank Q D' = Module.finrank Q U := by
    rw [e.finrank_eq, Module.finrank_prod, rankD, two_mul]
  have iso : ∀ x ∈ D', ∀ y ∈ D', C x y = 0 := by
    intro x hx y hy
    exact (form x y).trans (isotropic ⟨e x, hx⟩ ⟨e y, hy⟩)
  have : Module.Finite Q U := Module.Finite.equiv e.symm
  have selfOrthogonal : C.orthogonal D' = D' := by
    have le : D' ≤ C.orthogonal D' := fun y hy =>
      (C.mem_orthogonal_iff).mpr fun x hx => iso x hx y hy
    have dimOrthogonal := C.finrank_orthogonal (eighthForm_nondegenerate e B C alt nd form) D'
    exact (Submodule.eq_of_le_of_finrank_eq le (by omega)).symm
  refine ⟨D', p.comp e.toLinearMap, ⟨⟨c, fun x => projections (e x)⟩,
    ?_, rankD, half, iso, selfOrthogonal, ?_⟩⟩
  · rw [Submodule.map_comp, mapD, image]
  · intro σ x hx
    obtain ⟨m, hm⟩ := similitude σ
    change e (actU σ x) ∈ D
    rw [equivariance]
    exact invariant (act σ) m hm (stable σ) (e x) hx

end Transport

variable {k K : Type u} [Field k] [CharP k 3] [Field K] [CharP K 3] [Algebra k K]
  [IsAlgClosed K] [IsSepClosure k K]

local notation "V(" A ")" => (Q ⊗[R] T (Gp (K := K) A))
local notation "β" => Spec.map (CommRingCat.ofHom (algebraMap k K))

local instance productAbelian (X Y : Over (Spec (.of k))) [GrpObj X] [GrpObj Y]
    [IsAbelianVariety X] [IsAbelianVariety Y] : IsAbelianVariety (X ⊗ Y) := product_abelian X Y

variable (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]

local instance abelianForLagrangianSquare : IsAbelianVariety (A ⊗ A) := product_abelian A A

local instance abelianForLagrangianFourth : IsAbelianVariety (groundFourth A) :=
  product_abelian (A ⊗ A) (A ⊗ A)

local instance abelianForLagrangianEighth : IsAbelianVariety (groundEighth A) :=
  product_abelian (groundFourth A) (groundFourth A)

omit [CharP k 3] [IsSepClosure k K] in
private theorem groundThetaScalar_nondegenerate (L : A.left.Modules) [L.IsInvertible]
    (h : Nonempty (overPullback ι[A] L ≅ L)) (amp : AlgebraicGeometry.IsAmple A.hom L) :
    (groundThetaScalar (K := K) A L h).Nondegenerate :=
  geometricThetaScalarForm_nondegenerate (K := K) A
    ((Scheme.Modules.pullback (pullback.fst A.hom β)).obj L)
    (nonempty_iso_inv_geometricBaseChange (K := K) A L h) (amp.pullback_of_field K)

variable (L : A.left.Modules) [L.IsInvertible]
variable (h : Nonempty (overPullback ι[A] L ≅ L)) (amp : AlgebraicGeometry.IsAmple A.hom L)

local instance fourthLagrangianLineBundle : (fourthPolarization A L).IsInvertible :=
  productPolarization_isInvertible (A ⊗ A) (productPolarization A L)

local instance eighthLagrangianLineBundle : (eighthPolarization A L).IsInvertible :=
  productPolarization_isInvertible (groundFourth A) (fourthPolarization A L)

local notation "A₄" => ((A ⊗ A) ⊗ (A ⊗ A))
local notation "A₈" => (A₄ ⊗ A₄)
local notation "L₄" => productPolarization (A ⊗ A) (productPolarization A L)
local notation "h₄" => productPolarization_symmetric (A ⊗ A) (productPolarization A L)
  (productPolarization_symmetric A L h)
local notation "L₈" => productPolarization A₄ L₄
local notation "h₈" => productPolarization_symmetric A₄ L₄ h₄
local notation "B₁" => (groundThetaScalar (K := K) A L h)

set_option maxHeartbeats 1000000 in
/-- The ground theta form of the eightfold exterior polarization. -/
def eighthGroundThetaScalar : LinearMap.BilinForm Q V(A₈) :=
  groundThetaScalar (K := K) A₈ L₈ h₈

local notation "e₈" => rationalEighthTateEquiv (K := K) A
local notation "B₈" => eighthGroundThetaScalar (K := K) A L h

set_option maxHeartbeats 1500000 in
omit [IsSepClosure k K] in
private theorem eighthLagrangianForm (x y : V(A₈)) :
    B₈ x y = fourfoldForm B₁ (e₈ x).1 (e₈ y).1 + fourfoldForm B₁ (e₈ x).2 (e₈ y).2 := by
  simp only [eighthGroundThetaScalar, rationalEighthTateEquiv, rationalFourthTateEquiv,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply]
  exact eighthPolarization_form (K := K) A L h x y

set_option maxHeartbeats 1500000 in
omit [CharP K 3] [IsAlgClosed K] [IsSepClosure k K] in
private theorem eighthLagrangianEquivariant (σ : K ≃ₐ[k] K) (x : V(A₈)) :
    e₈ (rationalGeometricPointAction A₈ σ x) =
      ((fun i => rationalGeometricPointGalois A σ ((e₈ x).1 i)),
        fun i => rationalGeometricPointGalois A σ ((e₈ x).2 i)) := by
  simp only [rationalGeometricPointGalois_apply, rationalEighthTateEquiv,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, rationalProductTateEquiv_equivariant,
    rationalFourthTateEquiv_equivariant]

private theorem groundThetaScalar_similitude (σ : K ≃ₐ[k] K) :
    ∃ c : Q, ∀ x y, B₁ (rationalGeometricPointGalois A σ x) (rationalGeometricPointGalois A σ y) =
      c * B₁ x y :=
  geometricThetaScalar_similitude (K := K) A L
    (nonempty_iso_inv_geometricBaseChange (K := K) A L h) σ

set_option maxHeartbeats 800000 in
set_option linter.defProp false in
private def exists_arithmeticLagrangian_transport (W : Submodule Q V(A))
    (stable : ∀ (σ : K ≃ₐ[k] K) x, rationalGeometricPointAction A σ x ∈ W ↔ x ∈ W) :=
  let basis := (geometric_tate_basis (K := K) A).some
  have : Module.Finite R (T (Gp (K := K) A)) := Module.Finite.equiv basis.symm
  have equivariance := eighthLagrangianEquivariant (K := K) A
  have similitude := groundThetaScalar_similitude (K := K) A L h
  have stable' (σ : K ≃ₐ[k] K) (x : V(A)) : rationalGeometricPointGalois A σ x ∈ W ↔ x ∈ W := by
    simpa only [rationalGeometricPointGalois_apply] using stable σ x
  exists_transportedLagrangian e₈ B₁ B₈
    (groundThetaScalar_alt (K := K) A L h) (groundThetaScalar_nondegenerate (K := K) A L h amp)
    (eighthLagrangianForm (K := K) A L h) (rationalGeometricPointGalois A)
    (rationalGeometricPointAction A₈) equivariance similitude W stable'

set_option maxHeartbeats 1500000 in
/-- A stable Lagrangian in the eightfold Tate space and its recovery map. -/
abbrev ArithmeticLagrangianData (W : Submodule Q V(A)) (D : Submodule Q V(A₈))
    (p : V(A₈) →ₗ[Q] V(A)) : Prop :=
  LagrangianRecovery e₈ B₈ (rationalGeometricPointAction A₈) W D p

set_option maxHeartbeats 1500000 in
include amp in
/-- A stable subspace of the original Tate space is recovered by the specified ground-field
projection combination from a stable Lagrangian on the eightfold exterior polarization. -/
theorem exists_arithmeticLagrangian (W : Submodule Q V(A))
    (stable : ∀ (σ : K ≃ₐ[k] K) x, rationalGeometricPointAction A σ x ∈ W ↔ x ∈ W) :
    ∃ (D : Submodule Q V(A₈)) (p : V(A₈) →ₗ[Q] V(A)),
      ArithmeticLagrangianData A L h W D p :=
  exists_arithmeticLagrangian_transport (K := K) A L h amp W stable

section Graph

variable {J E : Over (Spec (.of k))} [GrpObj J] [GrpObj E] [IsAbelianVariety J] [IsAbelianVariety E]

omit [CharP K 3] [IsAlgClosed K] [IsSepClosure k K] in
private theorem graph_stable (u : V(J) →ₗ[Q] V(E))
    (equivariant : ∀ (σ : K ≃ₐ[k] K) x,
      u (rationalGeometricPointAction J σ x) = rationalGeometricPointAction E σ (u x))
    (σ : K ≃ₐ[k] K) (x : V(J ⊗ E)) :
    rationalGeometricPointAction (J ⊗ E) σ x ∈
      u.graph.comap (rationalProductTateEquiv (K := K)).toLinearMap ↔
      x ∈ u.graph.comap (rationalProductTateEquiv (K := K)).toLinearMap := by
  simp only [Submodule.mem_comap, LinearEquiv.coe_coe, LinearMap.mem_graph_iff,
    rationalProductTateEquiv_equivariant]
  rw [equivariant]
  constructor
  · intro hx
    apply (rationalGeometricPointGalois E σ).injective
    simpa only [rationalGeometricPointGalois_apply] using hx
  · exact congrArg (rationalGeometricPointAction E σ)

set_option maxHeartbeats 650000 in
set_option linter.defProp false in
/-- An equivariant rational Tate homomorphism is recovered through its graph in the
two original Tate coordinates. -/
def exists_arithmeticLagrangian_recovering_graph
    (M : (J ⊗ E).left.Modules) [M.IsInvertible]
    (symm : Nonempty (overPullback ι[J ⊗ E] M ≅ M)) (ample : AlgebraicGeometry.IsAmple (J ⊗ E).hom M)
    (u : V(J) →ₗ[Q] V(E))
    (equivariant : ∀ (σ : K ≃ₐ[k] K) x,
      u (rationalGeometricPointAction J σ x) = rationalGeometricPointAction E σ (u x)) :=
  exists_arithmeticLagrangian (K := K) (J ⊗ E) M symm ample
    (u.graph.comap (rationalProductTateEquiv (K := K)).toLinearMap) (graph_stable u equivariant)

end Graph
end
end Fpt.MilneConstant.TateGraph
