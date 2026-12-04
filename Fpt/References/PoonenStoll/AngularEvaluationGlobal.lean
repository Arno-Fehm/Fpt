import Fpt.References.PoonenStoll.AngularEvaluationTransport

/-! Global chart presentations for the functions in a Cassels–Tate lift,
and their evaluation using the exact transport in the local invariant formula. -/

namespace Fpt.PoonenStoll.HomogeneousSpace
noncomputable section
open Fpt.CharThree Fpt.Kummer Fpt.EllipticGalois Fpt.CompletedPlace EllipticFunction WeierstrassCurve
open scoped WeierstrassCurve.Affine Polynomial
attribute [local instance] Classical.decEq
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {k : Type} [Field k] [CharP k 3] {a b : RatFunc k} (ha : a ≠ 0)
variable (x : shaGroup a b)
local notation "K" => RatFunc k
local notation "S" => SeparableClosure K
local notation "W" => shortModel a b
local notation "WG" => ((W).toAffine⁄S)

/-- Choose the four coefficient polynomials once for each global function in
the family, independently of the place where they will be used. -/
theorem global_chart_presentations (family : Finset (globalFunctions a b ha x).Functions) :
    ∃ A B C D : family → S[X], ∀ f : family, (A f ≠ 0 ∨ B f ≠ 0) ∧ (C f ≠ 0 ∨ D f ≠ 0) ∧
      f.val.toMul.val = algebraMap (WG).CoordinateRing (WG).FunctionField (affineChart WG (A f) (B f)) /
        algebraMap (WG).CoordinateRing (WG).FunctionField (affineChart WG (C f) (D f)) := by
  classical
  choose A B C D h using fun f : family => exists_affineChart_fraction WG f.val.toMul.val f.val.toMul.ne_zero
  exact ⟨A,B,C,D,h⟩

variable (p : Place k)
local notation "L" => FieldAt p
local notation "T" => SeparableClosure L
local notation "V" => ((W).map (inclusion p))
local notation "WV" => ((V).toAffine⁄T)
local notation "zv" => (Divisor.localPointCocycle a b (representative a b x) p)

/-- Evaluation for the canonical global-to-local transport in `HasUnitAngularPoint`.
The coefficients are transported along the same embedding as the point cocycle. -/
theorem canonicalTransport_atTorsorPoint_chart (f : (globalFunctions a b ha x).Functions)
    (A B C D : S[X])
    (presentation : f.toMul.val = algebraMap (WG).CoordinateRing (WG).FunctionField (affineChart WG A B) /
      algebraMap (WG).CoordinateRing (WG).FunctionField (affineChart WG C D)) {r s : T} (h : (WV).Nonsingular r s)
    (hn : (A.map (chartEmbedding (inclusion p))).eval r + s * (B.map (chartEmbedding (inclusion p))).eval r ≠ 0)
    (hd : (C.map (chartEmbedding (inclusion p))).eval r + s * (D.map (chartEmbedding (inclusion p))).eval r ≠ 0) :
    letI : (W).IsElliptic := shortModel_elliptic ha
    letI algL : Algebra K L := (inclusion p).toAlgebra
    letI algT : Algebra K T := ((algebraMap L T).comp (inclusion p)).toAlgebra
    let tower : @IsScalarTower K L T algL.toSMul (Algebra.toSMul : SMul L T) algT.toSMul := IsScalarTower.of_algebraMap_eq' rfl
    let j : S →ₐ[K] T := IsSepClosed.lift
    let t : Brauer.FunctionTransport j (globalFunctions a b ha x) (torsorFunctionFieldAction V zv) :=
      canonicalTransport ha x p
    (atTorsorPoint V zv (.some r s h) (t.onFunctions f)).toMul.val =
      ((A.map j.toRingHom).eval r + s * (B.map j.toRingHom).eval r) /
      ((C.map j.toRingHom).eval r + s * (D.map j.toRingHom).eval r) := by
  letI : (W).IsElliptic := shortModel_elliptic ha
  exact atTorsorPoint_localChart (inclusion p) W (representative a b x) f A B C D presentation h hn hd

end
end Fpt.PoonenStoll.HomogeneousSpace
