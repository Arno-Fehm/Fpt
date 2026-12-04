import Fpt.References.PoonenStoll.AngularGalois
import Fpt.References.PoonenStoll.FunctionRestriction

/-! Extension of an elliptic function field along an embedding of coefficient
fields. The generators x and y are unchanged. This gives the geometric
restriction homomorphism in the untwisted coordinates. -/

namespace Fpt.PoonenStoll.EllipticFunction
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped WeierstrassCurve.Affine Polynomial.Bivariate

variable {K L : Type*} [Field K] [Field L]

/-- Extend the constants, allowing an equality to identify the resulting
Weierstrass model with the target model in a tower. -/
def extendFunction (W : WeierstrassCurve K) {V : WeierstrassCurve L}
    (j : K →+* L) (e : W.map j = V) : W.toAffine.FunctionField →+* V.toAffine.FunctionField :=
  e ▸ IsFractionRing.map (K := W.toAffine.FunctionField) (L := (W.map j).toAffine.FunctionField)
    (CoordinateRing.map_injective (W' := W.toAffine) j.injective)

variable (W : WeierstrassCurve K) {V : WeierstrassCurve L}
  (j : K →+* L) (e : W.map j = V)

theorem extendFunction_coord (z : W.toAffine.CoordinateRing) :
    extendFunction W j rfl (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField z) =
      algebraMap (W.map j).toAffine.CoordinateRing (W.map j).toAffine.FunctionField
        (CoordinateRing.map W.toAffine j z) := by
  simp only [extendFunction, IsFractionRing.map, IsLocalization.map_eq]

theorem extendFunction_constant (c : K) :
    extendFunction W j e (algebraMap K W.toAffine.FunctionField c) =
      algebraMap L V.toAffine.FunctionField (j c) := by
  subst V
  rw [IsScalarTower.algebraMap_apply K W.toAffine.CoordinateRing W.toAffine.FunctionField,
    IsScalarTower.algebraMap_apply L (W.map j).toAffine.CoordinateRing (W.map j).toAffine.FunctionField]
  rw [extendFunction_coord]
  congr 1
  change CoordinateRing.map W.toAffine j (AdjoinRoot.of _ (C c)) = AdjoinRoot.of _ (C (j c))
  simp only [CoordinateRing.map, AdjoinRoot.lift_of, RingHom.comp_apply, coe_mapRingHom, map_C]

theorem extendFunction_x : extendFunction W j e (xCoord W) = xCoord V := by
  subst V
  rw [xCoord, extendFunction_coord, xCoord]
  congr 1
  change CoordinateRing.map W.toAffine j (AdjoinRoot.of _ X) = AdjoinRoot.of _ X
  simp only [CoordinateRing.map, AdjoinRoot.lift_of, RingHom.comp_apply, coe_mapRingHom, map_X]

theorem extendFunction_y : extendFunction W j e (yCoord W) = yCoord V := by
  subst V
  rw [yCoord, extendFunction_coord, yCoord]
  congr 1
  change CoordinateRing.map W.toAffine j (AdjoinRoot.root _) = AdjoinRoot.root _
  exact AdjoinRoot.lift_root _

section Tower
variable [Algebra K L] [Algebra K (SeparableClosure L)] [IsScalarTower K L (SeparableClosure L)]
variable (i : SeparableClosure K →ₐ[K] SeparableClosure L)
local notation "Ks" => SeparableClosure K
local notation "Ls" => SeparableClosure L
local notation "WK" => (W.toAffine⁄Ks)
local notation "WL" => (W.map (algebraMap K L))
local notation "WT" => ((toAffine (W.map (algebraMap K L)))⁄Ls)

theorem geometricModel_map : (WK).map i.toRingHom = WT := by
  change (W.map (algebraMap K Ks)).map i.toRingHom =
    (W.map (algebraMap K L)).map (algebraMap L Ls)
  rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map, ← IsScalarTower.algebraMap_eq K L Ls]
  exact congrArg W.map (RingHom.ext i.commutes)

/-- The canonical extension of rational functions respects restriction of
Galois automorphisms on the coefficient fields. -/
def untwistedTransport : Brauer.FunctionTransport i (untwistedModel W) (untwistedModel WL) where
  fieldMap := extendFunction WK i.toRingHom (geometricModel_map W i)
  on_constants := extendFunction_constant WK i.toRingHom (geometricModel_map W i)
  equivariant σ f := by
    let m := extendFunction WK i.toRingHom (geometricModel_map W i)
    have h : m.comp (coefficientEquiv W (Brauer.restrictAut i σ)).toRingHom =
        (coefficientEquiv WL σ).toRingHom.comp m := by
      apply ringHom_ext WK
      · intro c
        have hi : i (Brauer.restrictAut i σ c) = σ (i c) := by
          let := i.toAlgebra
          exact Kummer.restrictGalois_apply K L Ks Ls σ c
        have hc := extendFunction_constant WK i.toRingHom (geometricModel_map W i)
        exact (congrArg m (coefficientEquiv_constant W _ c)).trans ((hc _).trans
          ((congrArg (algebraMap Ls (WT).FunctionField) hi).trans
          ((coefficientEquiv_constant WL σ (i c)).symm.trans
            (congrArg (coefficientEquiv WL σ) (hc c).symm))))
      · have hx := extendFunction_x WK i.toRingHom (geometricModel_map W i)
        exact (congrArg m (coefficientEquiv_x W _)).trans (hx.trans
          ((coefficientEquiv_x WL σ).symm.trans (congrArg (coefficientEquiv WL σ) hx.symm)))
      · have hy := extendFunction_y WK i.toRingHom (geometricModel_map W i)
        exact (congrArg m (coefficientEquiv_y W _)).trans (hy.trans
          ((coefficientEquiv_y WL σ).symm.trans (congrArg (coefficientEquiv WL σ) hy.symm)))
    exact DFunLike.congr_fun h f

end Tower
end
end Fpt.PoonenStoll.EllipticFunction
