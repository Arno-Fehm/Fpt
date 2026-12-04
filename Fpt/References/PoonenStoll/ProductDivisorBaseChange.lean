import Fpt.References.PoonenStoll.ProductBaseChange
import Fpt.References.PoonenStoll.OriginVerticalReduction

/-! Scalar extension of ordinary degree-zero and principal divisors,
independently of the chosen descent actions before and after extension. -/

namespace Fpt.PoonenStoll.Divisor
open Fpt.Kummer
noncomputable section
variable {G H A B : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [DistribMulAction G A]
  [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B] [DistribMulAction H B]
  (z : cocycles G A) (w : cocycles H B) (j : A →+ B)

def mapSupports : Divisors z →+ Divisors w := FreeAbelianGroup.map j

theorem mapSupports_point (P : A) : mapSupports z w j (point z P) = point w (j P) :=
  FreeAbelianGroup.map_of_apply _

theorem degree_mapSupports (D : Divisors z) : degree w (mapSupports z w j D) = degree z D := by
  have h : (degree w).comp (mapSupports z w j) = degree z := FreeAbelianGroup.lift_ext _ _ fun P => by
    change degree w (mapSupports z w j (point z P)) = degree z (point z P)
    rw [mapSupports_point, degree_point, degree_point]
  exact DFunLike.congr_fun h D

theorem abelSum_mapSupports (D : Divisors z) : abelSum w (mapSupports z w j D) = j (abelSum z D) := by
  have h : (abelSum w).comp (mapSupports z w j) = j.comp (abelSum z) := FreeAbelianGroup.lift_ext _ _ fun P => by
    change abelSum w (mapSupports z w j (point z P)) = j (abelSum z (point z P))
    rw [mapSupports_point, abelSum_point, abelSum_point]
  exact DFunLike.congr_fun h D

def mapPrincipalSupports : (abelMap z).ker →+ (abelMap w).ker where
  toFun D := ⟨⟨mapSupports z w j D.val.val,(degree_mapSupports z w j _).trans D.val.property⟩,
    (abelSum_mapSupports z w j _).trans ((congrArg j D.property).trans (map_zero j))⟩
  map_zero' := Subtype.ext (Subtype.ext (map_zero (mapSupports z w j)))
  map_add' D E := Subtype.ext (Subtype.ext ((mapSupports z w j).map_add D.val.val E.val.val))

theorem mapPrincipalSupports_translate (P : A) (D : (abelMap z).ker) :
    mapPrincipalSupports z w j (pullbackPrincipal z P D) =
      pullbackPrincipal w (j P) (mapPrincipalSupports z w j D) := by
  have h : (mapSupports z w j).comp (pullbackTranslation z P).toAddMonoidHom =
      (pullbackTranslation w (j P)).toAddMonoidHom.comp (mapSupports z w j) := by
    apply FreeAbelianGroup.lift_ext
    intro Q
    change mapSupports z w j (pullbackTranslation z P (point z Q)) =
      pullbackTranslation w (j P) (mapSupports z w j (point z Q))
    rw [pullbackTranslation_point,mapSupports_point,mapSupports_point,pullbackTranslation_point,map_sub]
  exact Subtype.ext (Subtype.ext (DFunLike.congr_fun h D.val.val))

end
end Fpt.PoonenStoll.Divisor

namespace Fpt.PoonenStoll.PrincipalDivisors
open WeierstrassCurve WeierstrassCurve.Affine Fpt.Kummer Divisor
noncomputable section
attribute [local instance] Classical.decEq
variable {K L : Type*} [Field K] [Field L]
  (W : WeierstrassCurve K) {V : WeierstrassCurve L} (j : K →+* L) (e : W.map j = V)
  {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [TopologicalSpace W.toAffine.Point] [IsTopologicalAddGroup W.toAffine.Point] [DistribMulAction G W.toAffine.Point]
  [TopologicalSpace V.toAffine.Point] [IsTopologicalAddGroup V.toAffine.Point] [DistribMulAction H V.toAffine.Point]
  (z : cocycles G W.toAffine.Point) (w : cocycles H V.toAffine.Point)

theorem functionOfPrincipalDivisor_extend (D : (abelMap z).ker) :
    functionOfPrincipalDivisor V.toAffine w (mapPrincipalSupports z w (EllipticFunction.extendGeometricPoint W j e) D) =
      (extendClasses W j e).toAdditive (functionOfPrincipalDivisor W.toAffine z D) := by
  let c := (functionOfPrincipalDivisor W.toAffine z D).toMul
  let f := rigidify W.toAffine c
  have h : (divisorIdeal W.toAffine D.val.val).toMul = toPrincipalIdeal W.toAffine.CoordinateRing W.toAffine.FunctionField f :=
    (ideal_functionOfPrincipalDivisor W.toAffine z D).symm.trans <|
    (congrArg (fun q => (principalIdealEquiv W.toAffine q).val) (mk_rigidify W.toAffine c).symm).trans
      (principalIdealEquiv_mk W.toAffine f)
  have he := EllipticFunction.generator_extend_model W j e D.val.val f h
  apply Additive.toMul.injective
  calc
    _ = QuotientGroup.mk (extendUnits W j e f) := (functionClass_eq_mk V.toAffine _ _).mpr he
    _ = extendClasses W j e c := (extendClasses_mk W j e f).symm.trans (congrArg _ (mk_rigidify W.toAffine c))

end
end Fpt.PoonenStoll.PrincipalDivisors
