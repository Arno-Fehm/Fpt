import Fpt.References.PoonenStoll.OriginCoefficients

/-! Galois conjugation of translations on the elliptic function field. -/

namespace Fpt.PoonenStoll.EllipticFunction
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate WeierstrassCurve.Affine

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k)
local notation "V" => (W.toAffine⁄K)
local notation "R" => WeierstrassCurve.Affine.CoordinateRing (W.toAffine⁄K)
local notation "F" => WeierstrassCurve.Affine.FunctionField (W.toAffine⁄K)

local instance baseFieldAlgebra : Algebra k F := ((algebraMap K F).comp (algebraMap k K)).toAlgebra
local instance baseFieldSMul : SMul k F := (baseFieldAlgebra W (K := K)).toSMul
local instance coefficientSMul : SMul K F := (inferInstance : Algebra K F).toSMul
local instance : IsScalarTower k K F := IsScalarTower.of_algebraMap_eq' rfl
local instance : IsScalarTower k k F := IsScalarTower.of_algebraMap_eq' rfl

private def coefficientOverBase (σ : Gal(K/k)) : F →ₐ[k] F where
  __ := (coefficientEquiv W σ).toRingHom
  commutes' c := by
    change coefficientEquiv W σ (algebraMap K F (algebraMap k K c)) = _
    rw [coefficientEquiv_constant, σ.commutes]
    rfl

attribute [local instance] Classical.decEq
variable [W.IsElliptic]
local instance : (V).IsElliptic := inferInstanceAs (W.map (algebraMap k K)).IsElliptic

private theorem coefficient_genericPoint (σ : Gal(K/k)) :
    Point.map (W' := W) (coefficientOverBase W σ) (genericPoint V) = genericPoint V :=
  (Point.some.injEq ..).mpr ⟨coefficientEquiv_x W σ, coefficientEquiv_y W σ⟩

omit [W.IsElliptic] in
private theorem coefficient_constantPoint (σ : Gal(K/k)) (P : Fpt.EllipticGalois.Points W K) :
    Point.map (W' := W) (coefficientOverBase W σ) (Point.baseChange K F P) =
      Point.baseChange K F (σ • P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    exact (Point.some.injEq ..).mpr ⟨coefficientEquiv_constant W σ x, coefficientEquiv_constant W σ y⟩

/-- Semilinear transport takes pullback by a translation to pullback by the
Galois-conjugate point on the base-changed elliptic curve. -/
theorem coefficient_translate (σ : Gal(K/k)) (P : Fpt.EllipticGalois.Points W K) (f : F) :
    coefficientEquiv W σ (translateFunction V P f) =
      translateFunction V (σ • P) (coefficientEquiv W σ f) := by
  have hpt : Point.map (W' := W) (coefficientOverBase W σ)
      (Point.map (W' := V) (translateFunction V P) (genericPoint V)) =
      Point.map (W' := V) (translateFunction V (σ • P)) (genericPoint V) := by
    let m := Point.map (W' := W) (coefficientOverBase W σ)
    let add : (W.toAffine⁄F).Point → (W.toAffine⁄F).Point → (W.toAffine⁄F).Point := (· + ·)
    have cmp (Q : Fpt.EllipticGalois.Points W K) :
        (genericPoint V + Point.baseChange (W' := V) K F Q) =
          add (genericPoint V) (Point.baseChange (W' := W) K F Q) := by
      cases Q <;> rfl
    refine (congrArg m ((translateFunction_genericPoint V P).trans (cmp P))).trans ?_
    refine (m.map_add _ _).trans ?_
    refine (congrArg₂ add (coefficient_genericPoint W σ) (coefficient_constantPoint W σ P)).trans ?_
    exact (cmp (σ • P)).symm.trans (translateFunction_genericPoint V (σ • P)).symm
  have hxy := Point.some.inj hpt
  have h : (coefficientEquiv W σ).toRingHom.comp (translateFunction V P).toRingHom =
      (translateFunction V (σ • P)).toRingHom.comp (coefficientEquiv W σ).toRingHom := by
    apply ringHom_ext V
    · intro c
      change coefficientEquiv W σ (translateFunction V P (algebraMap K F c)) =
        translateFunction V (σ • P) (coefficientEquiv W σ (algebraMap K F c))
      rw [AlgHom.commutes, coefficientEquiv_constant, AlgHom.commutes]
    · change _ = translateFunction V (σ • P) (coefficientEquiv W σ (xCoord V))
      rw [coefficientEquiv_x]
      exact hxy.1
    · change _ = translateFunction V (σ • P) (coefficientEquiv W σ (yCoord V))
      rw [coefficientEquiv_y]
      exact hxy.2
  exact DFunLike.congr_fun h f

end
end Fpt.PoonenStoll.EllipticFunction
