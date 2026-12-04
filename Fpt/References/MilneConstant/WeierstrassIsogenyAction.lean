import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
import Fpt.References.MilneConstant.ModelChangePoints

/-! The action of an algebraic change-of-variables isogeny on points,
compared with the coordinate formula used to compute its action on torsion. -/
namespace Fpt.MilneConstant.Supersingular
open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
variable {K : Type} [Field K] [DecidableEq K]

private theorem affine_congruences {L : Type*} [Field L] [Algebra K L]
    (w : TauCeti.Place K L) {X Y : L} {x y : K}
    (hx : w.valuation (X-algebraMap K L x)<1) (hy : w.valuation (Y-algebraMap K L y)<1)
    (u r s t : K) :
    w.valuation ((algebraMap K L u)^2*X+algebraMap K L r-algebraMap K L (u^2*x+r))<1 ∧
    w.valuation ((algebraMap K L u)^3*Y+(algebraMap K L u)^2*algebraMap K L s*X+algebraMap K L t-
      algebraMap K L (u^3*y+u^2*s*x+t))<1 := by
  let j := algebraMap K L
  have lt (c : K) (z : L) (hz : w.valuation z < 1) : w.valuation (j c*z)<1 := by
    rw [map_mul]
    by_cases hc : c=0
    · simp [j,hc]
    · rw [show w.valuation (j c) = 1 from Valuation.IsTrivialOn.eq_one (v := w.valuation) c hc,one_mul]
      exact hz
  constructor
  · convert lt (u^2) _ hx using 2 <;> simp [j] <;> ring
  · convert w.valuation.map_add_lt (lt (u^3) _ hy) (lt (u^2*s) _ hx) using 2 <;> simp [j] <;> ring

/-- TauCeti's algebraic isogeny from `W` to `C • W` acts on points by the
inverse of the usual coordinate change from `C • W` to `W`. -/
theorem variableChange_on_points (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K)
    (P : W.toAffine.Point) :
    (Isogeny.Hom.ofIsogeny (variableChangeIsogeny C (rfl : C • W = C • W))).pointMap P =
      (Point.addEquivVariableChange W C).symm P := by
  cases P with
  | zero => exact (Isogeny.Hom.pointMap_zero _).trans (map_zero _).symm
  | some x y h =>
    have hinv : (C.baseChange W.toAffine.FunctionField)⁻¹ = C⁻¹.baseChange W.toAffine.FunctionField :=
      (map_inv (VariableChange.mapHom (algebraMap K W.toAffine.FunctionField)) C).symm
    rw [Isogeny.Hom.pointMap_eq_iff, Isogeny.Hom.tautologicalPoint_ofIsogeny,
      variableChangeIsogeny_pullback, tautologicalPoint_variableChangePullback, genericPoint_eq_some,
      pointEquivVariableChange_symm_some, Point.coe_addEquivVariableChange_symm,
      Point.equivVariableChange_symm_some, Point.equivBaseChangeSelf_some,
      some_sub_baseChange_mem_polePoints_iff, coe_pointEquivDegreeOnePlace_some, hinv]
    simpa only [VariableChange.baseChange, VariableChange.map_u, VariableChange.map_r,
      VariableChange.map_s, VariableChange.map_t, Units.coe_map, MonoidHom.coe_ofClass] using
      affine_congruences _ (valuation_pointPlace_genericX_sub_lt_one W.toAffine h.1)
        (valuation_pointPlace_genericY_sub_lt_one W.toAffine h.1) (C⁻¹.u:K) C⁻¹.r C⁻¹.s C⁻¹.t

end
end Fpt.MilneConstant.Supersingular
