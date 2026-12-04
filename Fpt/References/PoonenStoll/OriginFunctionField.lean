import Fpt.Section03.General.EllipticGalois
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Ideal.GoingUp

/-! Generic points of a Weierstrass curve. A point over a field extension
whose x-coordinate is transcendental specializes the elliptic function field.
This realizes translation on rational functions by translating the generic
point using the actual elliptic group law. -/

namespace Fpt.PoonenStoll.EllipticFunction
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate WeierstrassCurve.Affine

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (W : WeierstrassCurve K)

/-- The two coordinate functions in the function field of the affine chart. -/
def xCoord : W.toAffine.FunctionField :=
  algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.of W.toAffine.polynomial X)

def yCoord : W.toAffine.FunctionField :=
  algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.root W.toAffine.polynomial)

private theorem eval_equation_iff (x y : L) :
    W.toAffine.polynomial.eval₂ (aeval x).toRingHom y = 0 ↔
      (W.toAffine⁄L).Equation x y := by
  rw [equation_iff', Affine.polynomial]
  simp only [eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_pow, map_mul, aeval_C, aeval_X]
  change _ ↔ y ^ 2 + algebraMap K L W.a₁ * x * y + algebraMap K L W.a₃ * y -
    (x ^ 3 + algebraMap K L W.a₂ * x ^ 2 + algebraMap K L W.a₄ * x + algebraMap K L W.a₆) = 0
  rw [add_mul]
  ring_nf

/-- The chart's universal coordinate functions satisfy the equation over its function field. -/
theorem genericEquation : (W.toAffine⁄W.toAffine.FunctionField).Equation (xCoord W) (yCoord W) := by
  apply (eval_equation_iff W _ _).mp
  let R := W.toAffine.CoordinateRing
  let F := W.toAffine.FunctionField
  let h : (aeval (xCoord W)).toRingHom = (algebraMap R F).comp (AdjoinRoot.of W.toAffine.polynomial) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, RingHom.comp_apply]
      exact IsScalarTower.algebraMap_apply K R F c
    · exact aeval_X (xCoord W)
  rw [h]
  exact (Polynomial.hom_eval₂ W.toAffine.polynomial (AdjoinRoot.of _)
    (algebraMap R F) (AdjoinRoot.root _)).symm.trans (by simp [AdjoinRoot.eval₂_root])

/-- The generic x-coordinate is transcendental over the coefficient field. -/
theorem transcendental_xCoord : Transcendental K (xCoord W) := by
  apply (transcendental_algebraMap_iff (IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField)).2
  apply (transcendental_algebraMap_iff (FaithfulSMul.algebraMap_injective K[X] W.toAffine.CoordinateRing)).2
  exact Polynomial.transcendental_X K

/-- Evaluate the affine coordinate ring at a point of the base-changed equation. -/
def evalChart {x y : L} (h : (W.toAffine⁄L).Equation x y) : W.toAffine.CoordinateRing →ₐ[K] L :=
  AdjoinRoot.liftAlgHom W.toAffine.polynomial (aeval x) y ((eval_equation_iff W x y).mpr h)

theorem evalChart_injective {x y : L} (h : (W.toAffine⁄L).Equation x y)
    (hx : Transcendental K x) : Function.Injective (evalChart W h) := by
  apply (injective_iff_map_eq_zero _).2
  intro u hu
  by_contra hn
  have hu' : u ∈ RingHom.ker (evalChart W h).toRingHom := hu
  let : Module.Finite K[X] W.toAffine.CoordinateRing := Module.Finite.of_basis (CoordinateRing.basis W)
  obtain ⟨p, hp, he⟩ := Algebra.IsIntegral.isIntegral (R := K[X]) u
  obtain ⟨i, hi, hmem⟩ := Ideal.exists_coeff_ne_zero_mem_comap_of_root_mem hn hu' hp.ne_zero he
  apply hi
  apply (transcendental_iff_injective.mp hx)
  rw [map_zero]
  exact (AdjoinRoot.liftAlgHom_of _ _ _ _ _).symm.trans hmem

/-- Specialization of the function field at a point whose x-coordinate is transcendental. -/
def evalFunction {x y : L} (h : (W.toAffine⁄L).Equation x y) (hx : Transcendental K x) :
    W.toAffine.FunctionField →ₐ[K] L := IsFractionRing.liftAlgHom (evalChart_injective W h hx)

@[simp] theorem evalFunction_x {x y : L} (h : (W.toAffine⁄L).Equation x y) (hx : Transcendental K x) :
    evalFunction W h hx (xCoord W) = x := by
  change IsFractionRing.lift (evalChart_injective W h hx) (algebraMap W.toAffine.CoordinateRing _ _) = x
  rw [IsFractionRing.lift_algebraMap]
  exact (AdjoinRoot.liftAlgHom_of _ _ _ _ _).trans (aeval_X x)

@[simp] theorem evalFunction_y {x y : L} (h : (W.toAffine⁄L).Equation x y) (hx : Transcendental K x) :
    evalFunction W h hx (yCoord W) = y := by
  change IsFractionRing.lift (evalChart_injective W h hx) (algebraMap W.toAffine.CoordinateRing _ _) = y
  rw [IsFractionRing.lift_algebraMap]
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

theorem functionHom_ext (f g : W.toAffine.FunctionField →ₐ[K] L)
    (hx : f (xCoord W) = g (xCoord W)) (hy : f (yCoord W) = g (yCoord W)) : f = g := by
  let R := W.toAffine.CoordinateRing
  let F := W.toAffine.FunctionField
  apply AlgHom.toRingHom_injective
  apply IsFractionRing.ringHom_ext (A := R)
  have h : f.toRingHom.comp (algebraMap R F) = g.toRingHom.comp (algebraMap R F) := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro c
        change f (algebraMap R F (algebraMap K R c)) = g (algebraMap R F (algebraMap K R c))
        rw [← IsScalarTower.algebraMap_apply K R F, f.commutes, g.commutes]
      · exact hx
    · exact hy
  exact DFunLike.congr_fun h

variable [DecidableEq K] [DecidableEq L]

/-- Points whose coordinates are algebraic over the original constant field. -/
def algebraicPoints : AddSubgroup (W.toAffine⁄L).Point :=
  (Point.map (W' := W.toAffine) (algebraicClosure K L).val).range

omit [DecidableEq K] [DecidableEq L] in
/-- On a Weierstrass curve an algebraic x-coordinate forces the y-coordinate
to be algebraic too, by the monic quadratic equation in y. -/
private theorem algebraic_y_of_x {x y : L} (hp : (W.toAffine⁄L).Equation x y)
    (hx : IsAlgebraic K x) : IsAlgebraic K y := by
  let S := algebraicClosure K L
  let x' : S := ⟨x, mem_algebraicClosure_iff.mpr hx⟩
  let poly : S[X] := ((W.toAffine⁄S).polynomial).map (Polynomial.evalRingHom x')
  have hm : poly.Monic := (monic_polynomial (W := W.toAffine⁄S)).map _
  apply isAlgebraic_iff_isIntegral.mpr
  apply isIntegral_trans (A := S) y
  refine ⟨poly, hm, ?_⟩
  change eval₂ (algebraMap S L) y (((W.toAffine⁄S).polynomial).map (Polynomial.evalRingHom x')) = 0
  rw [eval₂_map]
  have hcomp : (algebraMap S L).comp (Polynomial.evalRingHom x') = (aeval x : S[X] →ₐ[S] L).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      simp
    · simp [x']
  rw [hcomp]
  apply (eval_equation_iff (W.toAffine⁄S) x y).mpr
  have he : (W.toAffine⁄S)⁄L = W.toAffine⁄L := by
    change (W.map (algebraMap K S)).map (algebraMap S L) = W.map (algebraMap K L)
    rw [WeierstrassCurve.map_map, ← IsScalarTower.algebraMap_eq K S L]
  simpa only [he] using hp

omit [DecidableEq K] in
theorem affine_mem_algebraicPoints_iff {x y : L} (hp : (W.toAffine⁄L).Nonsingular x y) :
    Point.some x y hp ∈ algebraicPoints W ↔ IsAlgebraic K x := by
  constructor
  · rintro ⟨P, e⟩
    cases P with
    | zero => contradiction
    | some x' y' _ =>
      have h := (Point.some.inj e).1
      exact h ▸ (mem_algebraicClosure_iff.mp x'.property)
  · intro hx
    let S := algebraicClosure K L
    let x' : S := ⟨x, mem_algebraicClosure_iff.mpr hx⟩
    let y' : S := ⟨y, mem_algebraicClosure_iff.mpr (algebraic_y_of_x W hp.1 hx)⟩
    have h' := (W.toAffine.baseChange_nonsingular S.val.injective x' y').mp hp
    exact ⟨.some x' y' h', rfl⟩

theorem baseChange_mem_algebraicPoints (P : (W.toAffine⁄K).Point) :
    Point.baseChange K L P ∈ algebraicPoints W := by
  let S := algebraicClosure K L
  exact ⟨Point.baseChange K S P, Point.map_baseChange S.val P⟩

attribute [local instance] Classical.decEq
variable [W.IsElliptic]

/-- The point with coordinates the two generic coordinate functions. -/
def genericPoint : (W.toAffine⁄W.toAffine.FunctionField).Point :=
  .some _ _ ((equation_iff_nonsingular_of_Δ_ne_zero (by
    change (W.map (algebraMap K W.toAffine.FunctionField)).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact (_root_.map_ne_zero (algebraMap K W.toAffine.FunctionField)).2
      (by simpa only [W.coe_Δ'] using W.Δ'.ne_zero))).mp (genericEquation W))

theorem genericPoint_not_algebraic :
    genericPoint W ∉ algebraicPoints W := by
  exact fun h => transcendental_xCoord W ((affine_mem_algebraicPoints_iff W _).mp h)

/-- Giving a point with nonalgebraic coordinates gives a map of function fields. -/
def atPoint (Q : (W.toAffine⁄L).Point) (hQ : Q ∉ algebraicPoints W) :
    W.toAffine.FunctionField →ₐ[K] L := by
  cases Q with
  | zero => exact (hQ (AddSubgroup.zero_mem _)).elim
  | some x y h => exact evalFunction W h.1 (fun hx => hQ ((affine_mem_algebraicPoints_iff W h).2 hx))

theorem map_genericPoint_atPoint (Q : (W.toAffine⁄L).Point) (hQ : Q ∉ algebraicPoints W) :
    Point.map (W' := W) (atPoint W Q hQ) (genericPoint W) = Q := by
  cases Q with
  | zero => exact (hQ (AddSubgroup.zero_mem _)).elim
  | some x y h =>
    apply (Point.some.injEq ..).mpr
    have hx : Transcendental K x := fun hx => hQ ((affine_mem_algebraicPoints_iff W h).2 hx)
    exact ⟨evalFunction_x W h.1 hx, evalFunction_y W h.1 hx⟩

theorem hom_ext_genericPoint (f g : W.toAffine.FunctionField →ₐ[K] L)
    (h : Point.map (W' := W) f (genericPoint W) = Point.map (W' := W) g (genericPoint W)) :
    f = g := by
  have hxy := Point.some.inj h
  exact functionHom_ext W f g hxy.1 hxy.2

/-- Translation by a rational point preserves the generic locus. -/
theorem genericPoint_add_not_algebraic (P : (W.toAffine⁄K).Point) :
    genericPoint W + Point.baseChange K W.toAffine.FunctionField P ∉ algebraicPoints W := by
  intro h
  exact genericPoint_not_algebraic W ((AddSubgroup.add_mem_cancel_right _
    (baseChange_mem_algebraicPoints W P)).mp h)

/-- Pull back a rational function under translation by a rational point of the curve. -/
def translateFunction (P : (W.toAffine⁄K).Point) :
    W.toAffine.FunctionField →ₐ[K] W.toAffine.FunctionField :=
  atPoint W _ (genericPoint_add_not_algebraic W P)

theorem translateFunction_genericPoint (P : (W.toAffine⁄K).Point) :
    Point.map (W' := W) (translateFunction W P) (genericPoint W) =
      genericPoint W + Point.baseChange K W.toAffine.FunctionField P :=
  map_genericPoint_atPoint W _ _

@[simp] theorem translateFunction_zero :
    translateFunction W 0 = AlgHom.id K W.toAffine.FunctionField := by
  apply hom_ext_genericPoint
  rw [translateFunction_genericPoint, map_zero, add_zero]
  exact (Point.map_id _).symm

theorem translateFunction_add (P Q : (W.toAffine⁄K).Point) :
    translateFunction W (P + Q) = (translateFunction W P).comp (translateFunction W Q) := by
  apply hom_ext_genericPoint
  rw [← Point.map_map, translateFunction_genericPoint, translateFunction_genericPoint]
  simp only [map_add, translateFunction_genericPoint, Point.map_baseChange, add_assoc]

/-- Translation acts by field automorphisms, with inverse translation by `−P`. -/
def translateEquiv (P : (W.toAffine⁄K).Point) :
    W.toAffine.FunctionField ≃ₐ[K] W.toAffine.FunctionField :=
  AlgEquiv.ofAlgHom (translateFunction W P) (translateFunction W (-P))
    (by rw [← translateFunction_add, add_neg_cancel, translateFunction_zero])
    (by rw [← translateFunction_add, neg_add_cancel, translateFunction_zero])

end
end Fpt.PoonenStoll.EllipticFunction
