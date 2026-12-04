import Fpt.References.PoonenStoll.AngularDivisor
import Fpt.References.PoonenStoll.AngularEvaluationTransport
import Fpt.References.PoonenStoll.BoundaryLocalisation

/-! Scalar extension for the angular evaluation of a rational function at a
divisor on the twisted elliptic curve. The divisor and the function use the
same chosen extension of the ground-field embedding to separable closures. -/

namespace Fpt.PoonenStoll.EllipticFunction
open Fpt.Kummer Fpt.EllipticGalois WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option quotPrecheck false
variable {K L : Type} [Field K] [Field L]

private theorem leading_extend {A B : Type*} [Field A] [Field B] (U : WeierstrassCurve A)
    {V : WeierstrassCurve B} (i : A →+* B) (e : U.map i = V) (f : U.toAffine.FunctionField) :
    AngularComponent.functionLeading V.toAffine (extendFunction U i e f) = i (AngularComponent.functionLeading U.toAffine f) := by
  subst V
  exact AngularComponent.functionLeading_map U.toAffine i f

variable (W : WeierstrassCurve K) [W.IsElliptic] (ι : K →+* L)
local notation "S" => SeparableClosure K
local notation "T" => SeparableClosure L
local notation "WK" => (W.toAffine⁄S)
local notation "WL" => (W.map ι)
local notation "WT" => ((WL).toAffine⁄T)
variable (z : cocycles (Gal(SeparableClosure K/K)) (Points W (SeparableClosure K)))
local notation "zL" => ((fieldLocalisation W ι).cocycles z)
local notation "l" => (fieldPresentation W ι z)

def localDivisor : Divisor.Divisors z →+ Divisor.Divisors zL := FreeAbelianGroup.map (l).classes

theorem localDivisor_fixed (D : Divisor.Divisors z) (fixed : ∀ σ : Gal(S/K), σ • D = D)
    (τ : Gal(T/L)) : τ • localDivisor W ι z D = localDivisor W ι z D := by
  letI := ι.toAlgebra
  letI : Algebra K T := ((algebraMap L T).comp ι).toAlgebra
  let : IsScalarTower K L T := IsScalarTower.of_algebraMap_eq' rfl
  let j : S →ₐ[K] T := IsSepClosed.lift
  letI := j.toAlgebra
  let r := restrictGalois K L S T
  let g := extendPoints W L S T
  have hg := extendPoints_smul W L S T
  exact (Divisor.mapDivisors_smul z r g hg τ D).symm.trans
    (congrArg (Divisor.mapDivisors z r g hg) (fixed (r τ)))

theorem degree_localDivisor (D : Divisor.Divisors z) :
    Divisor.degree zL (localDivisor W ι z D) = Divisor.degree z D := by
  let eq : (Divisor.degree zL).comp (localDivisor W ι z) = Divisor.degree z :=
    FreeAbelianGroup.lift_ext _ _ fun P => by
      change Divisor.degree zL (FreeAbelianGroup.map (l).classes (FreeAbelianGroup.of P)) = _
      rw [FreeAbelianGroup.map_of_apply]
      exact (Divisor.degree_point _ _).trans (Divisor.degree_point _ _).symm
  exact DFunLike.congr_fun eq D

def localScalar : Brauer.Scalars K →+ Brauer.Scalars L :=
  (Units.map (chartEmbedding ι).toMonoidHom).toAdditive

theorem atTorsorPoint_local (P : Points W S) (f : (torsorFunctionFieldAction W z).Functions) :
    atTorsorPoint WL zL ((l).classes P) (localChartFunction ι W z f) = localScalar ι (atTorsorPoint W z P f) := by
  letI := ι.toAlgebra
  letI : Algebra K T := ((algebraMap L T).comp ι).toAlgebra
  let : IsScalarTower K L T := IsScalarTower.of_algebraMap_eq' rfl
  let j : S →ₐ[K] T := IsSepClosed.lift
  letI := j.toAlgebra
  have e : (WK).map j.toRingHom = WT := geometricModel_map W j
  letI : (WK).IsElliptic := inferInstanceAs (W.map (algebraMap K S)).IsElliptic
  letI : (WT).IsElliptic := inferInstanceAs ((W.map ι).map (algebraMap L T)).IsElliptic
  apply congrArg Additive.ofMul
  apply Units.ext
  have hp : (l).classes P = extendGeometricPoint WK j.toRingHom e P := (extendGeometricPoint_local W (L := L) P).symm
  change AngularComponent.functionLeading WT (translateFunction WT ((l).classes P)
    (extendFunction WK j.toRingHom e f.toMul.val)) = j (AngularComponent.functionLeading WK (translateFunction WK P f.toMul.val))
  have tr := (extendFunction_translate WK (V := WT) j.toRingHom e P f.toMul.val).symm
  exact (congrArg (fun p : (WT).Point => AngularComponent.functionLeading WT
      (translateFunction WT p (extendFunction WK j.toRingHom e f.toMul.val))) hp).trans
    ((congrArg (AngularComponent.functionLeading WT) tr).trans (leading_extend WK j.toRingHom e _))

theorem atTorsorDivisor_local (D : Divisor.Divisors z) (f : (torsorFunctionFieldAction W z).Functions) :
    atTorsorDivisor WL zL (localDivisor W ι z D) (localChartFunction ι W z f) =
      localScalar ι (atTorsorDivisor W z D f) := by
  have h : ((AddMonoidHom.eval (localChartFunction ι W z f)).comp (atTorsorDivisor WL zL)).comp
      (localDivisor W ι z) = (localScalar ι).comp ((AddMonoidHom.eval f).comp (atTorsorDivisor W z)) := by
    apply FreeAbelianGroup.lift_ext
    intro P
    change atTorsorDivisor WL zL (FreeAbelianGroup.map (l).classes (FreeAbelianGroup.of P)) _ = _
    rw [FreeAbelianGroup.map_of_apply]
    change atTorsorDivisor WL zL (Divisor.point zL ((l).classes P)) _ = localScalar ι (atTorsorDivisor W z (Divisor.point z P) f)
    rw [atTorsorDivisor_point, atTorsorDivisor_point]
    exact atTorsorPoint_local W ι z P f
  exact DFunLike.congr_fun h D

end
end Fpt.PoonenStoll.EllipticFunction
