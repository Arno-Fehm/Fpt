import Fpt.References.PoonenStoll.AngularEvaluationChart
import Fpt.References.PoonenStoll.AngularEvaluationTorsor
import Fpt.References.PoonenStoll.CanonicalRows

/-! Polynomial presentations over the global geometric field evaluate in the
local torsor chart by applying the chosen embedding to their coefficients. -/

namespace Fpt.PoonenStoll
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine EllipticFunction Fpt.EllipticGalois Fpt.Kummer
open scoped WeierstrassCurve.Affine Polynomial
attribute [local instance] Classical.decEq
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

namespace EllipticFunction
variable {K L : Type} [Field K] [Field L] (ι : K →+* L)

/-- The embedding of separable closures in the chosen localization of cocycles. -/
def chartEmbedding : SeparableClosure K →+* SeparableClosure L := by
  letI := ι.toAlgebra
  letI : Algebra K (SeparableClosure L) := ((algebraMap L (SeparableClosure L)).comp ι).toAlgebra
  exact (IsSepClosed.lift : SeparableClosure K →ₐ[K] SeparableClosure L).toRingHom

@[simp] theorem chartEmbedding_base (c : K) :
    chartEmbedding ι (algebraMap K (SeparableClosure K) c) = algebraMap L (SeparableClosure L) (ι c) := by
  letI := ι.toAlgebra
  letI : Algebra K (SeparableClosure L) := ((algebraMap L (SeparableClosure L)).comp ι).toAlgebra
  exact (IsSepClosed.lift : SeparableClosure K →ₐ[K] SeparableClosure L).commutes c

variable (W : WeierstrassCurve K) [W.IsElliptic]
variable (z : cocycles Gal(SeparableClosure K/K) (Points W (SeparableClosure K)))
local notation "WG" => (W.toAffine⁄(SeparableClosure K))
local notation "V" => (W.map ι)
local notation "WV" => ((V).toAffine⁄(SeparableClosure L))
local notation "zv" => ((fieldLocalisation W ι).cocycles z)

/-- The actual map induced by `twistedTransportAlong` on functions of the torsor. -/
def localChartFunction (f : (torsorFunctionFieldAction W z).Functions) :
    (torsorFunctionFieldAction V zv).Functions := by
  letI := ι.toAlgebra
  letI : Algebra K (SeparableClosure L) := ((algebraMap L (SeparableClosure L)).comp ι).toAlgebra
  letI : IsScalarTower K L (SeparableClosure L) := IsScalarTower.of_algebraMap_eq' rfl
  let j : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  let t : Brauer.FunctionTransport j (torsorFunctionFieldAction W z) (torsorFunctionFieldAction V zv) :=
    twistedTransportAlong W ι z
  exact t.onFunctions f

/-- Scalar extension carries a chosen global presentation to the same
four polynomials with all coefficients mapped along the localization embedding. -/
theorem localChartFunction_presentation (f : (torsorFunctionFieldAction W z).Functions)
    (A B C D : (SeparableClosure K)[X])
    (presentation : f.toMul.val = algebraMap (WG).CoordinateRing _ (affineChart WG A B) /
      algebraMap (WG).CoordinateRing _ (affineChart WG C D)) :
    let j := chartEmbedding ι
    (localChartFunction ι W z f).toMul.val =
      algebraMap (WV).CoordinateRing _ (affineChart WV (A.map j) (B.map j)) /
      algebraMap (WV).CoordinateRing _ (affineChart WV (C.map j) (D.map j)) := by
  letI := ι.toAlgebra
  letI : Algebra K (SeparableClosure L) := ((algebraMap L (SeparableClosure L)).comp ι).toAlgebra
  letI : IsScalarTower K L (SeparableClosure L) := IsScalarTower.of_algebraMap_eq' rfl
  let j : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  change extendFunction WG j.toRingHom (geometricModel_map W j) f.toMul.val = _
  rw [presentation, map_div₀, extendFunction_affineChart, extendFunction_affineChart]
  rfl

/-- At an affine point where the transported numerator and denominator
are nonzero, angular evaluation is the quotient of their polynomial values. -/
theorem atTorsorPoint_localChart (f : (torsorFunctionFieldAction W z).Functions)
    (A B C D : (SeparableClosure K)[X])
    (presentation : f.toMul.val = algebraMap (WG).CoordinateRing _ (affineChart WG A B) /
      algebraMap (WG).CoordinateRing _ (affineChart WG C D))
    {r s : SeparableClosure L} (h : (WV).Nonsingular r s)
    (hn : (A.map (chartEmbedding ι)).eval r + s * (B.map (chartEmbedding ι)).eval r ≠ 0)
    (hd : (C.map (chartEmbedding ι)).eval r + s * (D.map (chartEmbedding ι)).eval r ≠ 0) :
    (atTorsorPoint V zv (.some r s h) (localChartFunction ι W z f)).toMul.val =
      ((A.map (chartEmbedding ι)).eval r + s * (B.map (chartEmbedding ι)).eval r) /
      ((C.map (chartEmbedding ι)).eval r + s * (D.map (chartEmbedding ι)).eval r) := by
  letI : (WV).IsElliptic := inferInstanceAs ((W.map ι).map (algebraMap L (SeparableClosure L))).IsElliptic
  have val (P Q : (SeparableClosure K)[X]) := affineValue_affineChart WV h (P.map (chartEmbedding ι)) (Q.map (chartEmbedding ι))
  simpa only [val] using atTorsorPoint_fraction V zv h (localChartFunction ι W z f) _ _
    (localChartFunction_presentation ι W z f A B C D presentation)
    (by rwa [val A B]) (by rwa [val C D])

end EllipticFunction
end
end Fpt.PoonenStoll
