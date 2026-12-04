import Fpt.References.PoonenStoll.ProductDivisorBaseChange
import Fpt.References.PoonenStoll.OriginShortTranslation

/-! Compatibility of principal functions with translations descends from
a coefficient extension. In particular it holds for a short elliptic
curve in characteristic three over the generic field of a second curve. -/

namespace Fpt.PoonenStoll.EllipticFunction
open WeierstrassCurve WeierstrassCurve.Affine Fpt.Kummer Fpt.CharThree Fpt.EllipticGalois
open Divisor PrincipalDivisors
open scoped WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1300000

private theorem translation_descends {K L : Type*} [Field K] [Field L]
    (W : WeierstrassCurve K) {V : WeierstrassCurve L} [W.IsElliptic] [V.IsElliptic]
    (j : K →+* L) (e : W.map j = V)
    {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [TopologicalSpace W.toAffine.Point] [IsTopologicalAddGroup W.toAffine.Point] [DistribMulAction G W.toAffine.Point]
    [TopologicalSpace V.toAffine.Point] [IsTopologicalAddGroup V.toAffine.Point] [DistribMulAction H V.toAffine.Point]
    (z : cocycles G W.toAffine.Point) (w : cocycles H V.toAffine.Point)
    (up : ∀ (T : V.toAffine.Point) (D : (abelMap w).ker), functionOfPrincipalDivisor V.toAffine w (pullbackPrincipal w T D) =
      translateClasses V T (functionOfPrincipalDivisor V.toAffine w D))
    (T : W.toAffine.Point) (D : (abelMap z).ker) :
    functionOfPrincipalDivisor W.toAffine z (pullbackPrincipal z T D) =
      translateClasses W T (functionOfPrincipalDivisor W.toAffine z D) := by
  let g := extendGeometricPoint W j e
  let μ := (extendClasses W j e).toAdditive
  have inj : Function.Injective μ := fun _ _ h => Additive.toMul.injective (extendClasses_injective W j e (congrArg Additive.toMul h))
  apply inj
  calc
    _ = functionOfPrincipalDivisor V.toAffine w (mapPrincipalSupports z w g (pullbackPrincipal z T D)) :=
      (functionOfPrincipalDivisor_extend W j e z w _).symm
    _ = _ := congrArg (functionOfPrincipalDivisor V.toAffine w) (mapPrincipalSupports_translate z w g T D)
    _ = _ := up (g T) (mapPrincipalSupports z w g D)
    _ = _ := congrArg (translateClasses V (g T)) (functionOfPrincipalDivisor_extend W j e z w D)
    _ = _ := (extendClasses_translate W j e T _).symm

private def trivialPointAction (A : Type*) [AddCommGroup A] : DistribMulAction Unit A where
  smul _ P := P
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_add _ _ _ := rfl
  smul_zero _ := rfl

variable {K : Type} [Field K] [CharP K 3] {a b : K} [(shortModel a b).IsElliptic]
local notation "W" => shortModel a b
local notation "V" => WeierstrassCurve.toAffine (shortModel a b)

private theorem short_translation_of_extension {L : Type} [Field L] [CharP L 3] [IsSepClosed L]
    (j : K →+* L) (ha : a ≠ 0)
    {G : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace (V).Point] [IsTopologicalAddGroup (V).Point] [DistribMulAction G (V).Point]
    (z : cocycles G (V).Point) (T : (V).Point) (D : (abelMap z).ker) :
    functionOfPrincipalDivisor V z (pullbackPrincipal z T D) =
      translateClasses W T (functionOfPrincipalDivisor V z D) := by
  let U := shortModel (j a) (j b)
  let e : (W).map j = U := shortModel_map j a b
  let ha' : j a ≠ 0 := (map_ne_zero_iff j j.injective).mpr ha
  let : U.IsElliptic := shortModel_elliptic ha'
  letI : TopologicalSpace U.toAffine.Point := ⊥
  let : DiscreteTopology U.toAffine.Point := ⟨rfl⟩
  letI : DistribMulAction Unit U.toAffine.Point := trivialPointAction _
  let w : cocycles Unit U.toAffine.Point := 0
  exact translation_descends W j e z w (short_translation_equivariant ha' w) T D

theorem short_translation_over_field (ha : a ≠ 0)
    {G : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace (V).Point] [IsTopologicalAddGroup (V).Point] [DistribMulAction G (V).Point]
    (z : cocycles G (V).Point) (T : (V).Point) (D : (abelMap z).ker) :
    functionOfPrincipalDivisor V z (pullbackPrincipal z T D) =
      translateClasses W T (functionOfPrincipalDivisor V z D) :=
  short_translation_of_extension (algebraMap K (SeparableClosure K)) ha z T D

end
end Fpt.PoonenStoll.EllipticFunction
