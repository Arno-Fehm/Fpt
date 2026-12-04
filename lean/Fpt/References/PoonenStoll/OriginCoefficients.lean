import Fpt.References.PoonenStoll.OriginFunctionField

/-! Semilinear transport on the elliptic function field. A Galois
automorphism acts on the coefficients and fixes the two coordinate
functions. This intertwines translation by a point and by its conjugate. -/

namespace Fpt.PoonenStoll.EllipticFunction
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate WeierstrassCurve.Affine

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k)
local notation "V" => (W.toAffine⁄K)
local notation "R" => WeierstrassCurve.Affine.CoordinateRing (W.toAffine⁄K)
local notation "F" => WeierstrassCurve.Affine.FunctionField (W.toAffine⁄K)

/-- Two ring maps out of an elliptic function field agree if they agree on the
constants and on the two coordinate functions. The maps may be semilinear. -/
theorem ringHom_ext {K' F' : Type*} [Field K'] [Field F'] (W' : WeierstrassCurve K')
    (f g : W'.toAffine.FunctionField →+* F')
    (hc : ∀ c : K', f (algebraMap K' _ c) = g (algebraMap K' _ c))
    (hx : f (xCoord W') = g (xCoord W')) (hy : f (yCoord W') = g (yCoord W')) : f = g := by
  let R' := W'.toAffine.CoordinateRing
  let M := W'.toAffine.FunctionField
  apply IsFractionRing.ringHom_ext (A := R')
  have h : f.comp (algebraMap R' M) = g.comp (algebraMap R' M) := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro c
        change f (algebraMap R' M (algebraMap K' R' c)) = g (algebraMap R' M (algebraMap K' R' c))
        rw [← IsScalarTower.algebraMap_apply K' R' M]
        exact hc c
      · exact hx
    · exact hy
  exact DFunLike.congr_fun h

/-- Coefficient transport on the affine chart of a curve defined over the fixed field. -/
def coefficientChart (σ : Gal(K/k)) : R ≃+* R := by
  apply AdjoinRoot.mapRingEquiv (Polynomial.mapEquiv σ.toRingEquiv) (V).polynomial (V).polynomial
  apply Associated.of_eq
  have h : (V).map σ.toRingHom = V := by
    change (W.map (algebraMap k K)).map σ.toRingHom = W.map (algebraMap k K)
    rw [WeierstrassCurve.map_map]
    congr 1
    exact RingHom.ext σ.commutes
  exact ((V).map_polynomial σ.toRingHom).symm.trans (congrArg Affine.polynomial h)

/-- Coefficient transport on the function field fixes x and y. -/
def coefficientEquiv (σ : Gal(K/k)) : F ≃+* F :=
  IsFractionRing.ringEquivOfRingEquiv (coefficientChart W σ)

@[simp] theorem coefficientEquiv_constant (σ : Gal(K/k)) (c : K) :
    coefficientEquiv W σ (algebraMap K F c) = algebraMap K F (σ c) := by
  rw [IsScalarTower.algebraMap_apply K R F, IsScalarTower.algebraMap_apply K R F (σ c)]
  rw [coefficientEquiv, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  congr 1
  change coefficientChart W σ (AdjoinRoot.of (V).polynomial (C c)) = AdjoinRoot.of (V).polynomial (C (σ c))
  simp only [coefficientChart, AdjoinRoot.coe_mapRingEquiv, AdjoinRoot.map_of]
  exact congrArg (AdjoinRoot.of _) (Polynomial.map_C σ.toRingHom)

@[simp] theorem coefficientEquiv_x (σ : Gal(K/k)) :
    coefficientEquiv W σ (xCoord V) = xCoord V := by
  rw [xCoord, coefficientEquiv, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  congr 1
  simp only [coefficientChart, AdjoinRoot.coe_mapRingEquiv, AdjoinRoot.map_of]
  exact congrArg (AdjoinRoot.of _) (Polynomial.map_X σ.toRingHom)

@[simp] theorem coefficientEquiv_y (σ : Gal(K/k)) :
    coefficientEquiv W σ (yCoord V) = yCoord V := by
  rw [yCoord, coefficientEquiv, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp only [coefficientChart, AdjoinRoot.coe_mapRingEquiv, AdjoinRoot.map_root]

def coefficientAction : Gal(K/k) →* (F ≃+* F) where
  toFun := coefficientEquiv W
  map_one' := by
    apply RingEquiv.toRingHom_injective
    apply ringHom_ext V
    · intro c; exact (coefficientEquiv_constant W 1 c).trans rfl
    · exact coefficientEquiv_x W 1
    · exact coefficientEquiv_y W 1
  map_mul' σ τ := by
    apply RingEquiv.toRingHom_injective
    apply ringHom_ext V
    · intro c
      change coefficientEquiv W (σ*τ) _ = coefficientEquiv W σ (coefficientEquiv W τ _)
      simp
    · change coefficientEquiv W (σ*τ) _ = coefficientEquiv W σ (coefficientEquiv W τ (xCoord V))
      simp
    · change coefficientEquiv W (σ*τ) _ = coefficientEquiv W σ (coefficientEquiv W τ (yCoord V))
      simp

end
end Fpt.PoonenStoll.EllipticFunction
